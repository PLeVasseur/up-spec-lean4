import UPProtocol.Spec.Wires.Identity

/-!
# Profile E2E receiving-route declarations and role-preserving diagnostics

Owns the Rust-profile receiving-declaration validation above neutral
`UPProtocol.Spec.Wires.Identity`, binding each receiving plan to an explicit receiving role
identifier and preserving the refused receiving role, tagged failure origin, sending role
(for arbitrary sending-role strings, including `"receiver"`), offending sender and detailed
cause on every refusal.

## Main definitions

`IssueOrigin`, `ReceivingPlan`, `ReceivingIssue`, `ValidatedPlan`, `validateTagged`,
`issueOrigin`, `validateReceiving`.

## Main theorems

See `UPProtocol.Thm.Profile.Wires.Identity`.

## up-spec References

* `safety/requirements/up-rust/up-l1/wires/e2e/receiving-declarations.adoc`
  * `req~ssr-e2e-receiving-role-refusal-role-named~1`
  * `req~ssr-e2e-receiving-role-refusal-sender-named~2`
* `safety/requirements/up-rust/up-l1/wires/e2e/data-id-derivation.adoc`
  * `req~ssr-e2e-authority-context-checked~1` (refined by the neutral `authorityAgreement`,
    which keeps optional configuration separate from the mandatory locality declaration)
  * `req~ssr-e2e-locality-agreement-checked~1`
  * `req~ssr-e2e-locality-refusal-names-role~1`
-/

namespace UPProtocol.Profile.Wires.Identity

open UPProtocol.Wires.E2E

/-- Tagged origin distinguishing receiver-level validation failures from sender-relation
validation failures without reserving any role string such as `"receiver"`. -/
inductive IssueOrigin where
  /-- Failure arose on the receiving role's own declaration, route key, or authority config. -/
  | receiver
  /-- Failure arose on a declared sending relation, preserving its exact role label
  (including `"receiver"`). -/
  | senderRelation (role : String)
  deriving DecidableEq, Repr

/-- Project the optional sending-role label from a tagged `IssueOrigin`. -/
def IssueOrigin.sendingRole : IssueOrigin → Option String
  | .receiver => none
  | .senderRelation r => some r

/-- Receiving route plan pairing an explicit receiving role identifier with its neutral
E2E plan. -/
structure ReceivingPlan where
  /-- Explicit receiving role identifier (e.g., `"subscriber"` or `"rpc-server"`). -/
  receivingRole : String
  /-- Underlying neutral E2E plan. -/
  plan : Plan
  deriving DecidableEq, Repr

/-- Receiving-declaration error carrying the refused receiving role, optional sending role,
offending raw sender, problem cause, and tagged failure origin. -/
structure ReceivingIssue where
  /-- Receiving route key. -/
  route : RouteKey
  /-- Refused receiving role identifier (never lost, even on sender-relation failures). -/
  receivingRole : String
  /-- Offending sending role when a relation failed (preserved for arbitrary strings). -/
  sendingRole : Option String
  /-- Affected raw sender when applicable. -/
  sender : Option RawSource
  /-- Exact validation failure cause. -/
  problem : Problem
  /-- Tagged origin distinguishing receiver-level from relation-level failures. -/
  origin : IssueOrigin
  /-- Full affected set in declaration order, including the first sender when present. -/
  affectedSenders : List RawSource
  deriving DecidableEq, Repr

/-- Validated receiving plan carrying its derived Data-ID table and proof witness. -/
structure ValidatedPlan (rp : ReceivingPlan) where
  /-- Enabled numerical sender IDs. -/
  ids : List Nat
  /-- Proof that neutral validation succeeded. -/
  valid : validate rp.plan = .ok ids

/-- Tagged mirror of neutral `checkRelation` that classifies receiver-level and
sender-relation failures with `IssueOrigin` instead of inspecting sentinel role strings. -/
def checkRelationTagged (p : Plan) (r : Relation) : Except (IssueOrigin × Issue) Nat := do
  let bad := fun why =>
    (IssueOrigin.senderRelation r.role, Issue.mk p.key r.role (some r.sender) why [r.sender])
  let shared := fun (xs : List RawSource) why =>
    let affected := if r.sender ∈ xs then xs else r.sender :: xs
    (IssueOrigin.receiver, Issue.mk p.key "receiver" (some r.sender) why affected)
  if {r.key with locality := p.key.locality} ≠ p.key then throw (bad .routeMismatch)
  if r.key.locality = .missing then throw (bad .missingLocality)
  let some peer := context r.key.locality | throw (bad .invalidLocality)
  let some here := context p.key.locality |
    throw (shared (p.senders.map Relation.sender) .invalidLocality)
  if required p.key r.sender then
    match authorityAgreement p.configured p.key.locality with
    | .error why => throw (shared (emptyAuthoritySenders p) why)
    | .ok false => throw (shared (emptyAuthoritySenders p) .authorityMismatch)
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

/-- Tagged mirror of neutral `collectIDs` preserving exact declaration-order diagnostics. -/
def collectIDsTagged (p : Plan) (seen : List RawSource) (ids : List Nat) :
    List Relation → Except (IssueOrigin × Issue) (List Nat)
  | [] => .ok ids.reverse
  | r :: rs => do
    let bad := fun why =>
      (IssueOrigin.senderRelation r.role, Issue.mk p.key r.role (some r.sender) why [r.sender])
    let n ← checkRelationTagged p r
    if r.sender ∈ seen then throw (bad .duplicateSender)
    if n ∈ ids then throw (bad .collision)
    collectIDsTagged p (r.sender :: seen) (n :: ids) rs

/-- Tagged mirror of neutral `validate` returning both `IssueOrigin` and the neutral `Issue`. -/
def validateTagged (p : Plan) : Except (IssueOrigin × Issue) (List Nat) :=
  let receiver := fun why =>
    (IssueOrigin.receiver, Issue.mk p.key "receiver" (p.senders.head?.map Relation.sender)
      why (p.senders.map Relation.sender))
  if p.key.locality = .missing then .error (receiver .missingLocality)
  else if (context p.key.locality).isNone then .error (receiver .invalidLocality)
  else if !validRouteKey p.key then .error (receiver .invalidTuple)
  else if p.key.sink.any (fun dest => dest.authority.isEmpty) then
    match authorityAgreement p.configured p.key.locality with
    | .error why => .error (receiver why)
    | .ok false => .error (receiver .authorityMismatch)
    | .ok true => collectIDsTagged p [] [] p.senders
  else collectIDsTagged p [] [] p.senders

/-- Determine the tagged origin of a plan's validation refusal without relying on any
reserved role string. -/
def issueOrigin (p : Plan) : IssueOrigin :=
  match validateTagged p with
  | .error (origin, _) => origin
  | .ok _ => .receiver

/-- Validate a receiving plan and preserve the receiving role, tagged origin, sending role
(for arbitrary strings including `"receiver"`), offending sender and reason on every refusal. -/
def validateReceiving (rp : ReceivingPlan) : Except ReceivingIssue (ValidatedPlan rp) :=
  match h : validate rp.plan with
  | .ok ids => .ok ⟨ids, h⟩
  | .error iss =>
    let origin := issueOrigin rp.plan
    .error ⟨iss.route, rp.receivingRole, origin.sendingRole, iss.sender, iss.problem, origin,
      iss.affectedSenders⟩

end UPProtocol.Profile.Wires.Identity
