import UPProtocol.Spec.Wires.Identity

/-!
# Profile E2E receiving-route declarations and role-preserving diagnostics

Owns the Rust-profile receiving-declaration validation above neutral
`UPProtocol.Spec.Wires.Identity`, binding each receiving plan to an explicit receiving role
identifier and preserving the refused receiving role, sending role, offending sender and
detailed cause on every refusal.

## Main definitions

`ReceivingPlan`, `ReceivingIssue`, `ValidatedPlan`, `validateReceiving`.

## Main theorems

See `UPProtocol.Thm.Profile.Wires.Identity`.

## up-spec References

* `safety/requirements/up-rust/up-l1/wires/e2e/receiving-declarations.adoc`
* `safety/requirements/up-rust/up-l1/wires/e2e/data-id-derivation.adoc`
  * `req~ssr-e2e-authority-context-checked~1` (refined by the neutral `authorityAgreement`,
    which keeps optional configuration separate from the mandatory locality declaration,
    )
  * `req~ssr-e2e-locality-agreement-checked~1`
-/

namespace UPProtocol.Profile.Wires.Identity

open UPProtocol.Wires.E2E

/-- Receiving route plan pairing an explicit receiving role identifier with its neutral
E2E plan. -/
structure ReceivingPlan where
  /-- Explicit receiving role identifier (e.g., `"subscriber"` or `"rpc-server"`). -/
  receivingRole : String
  /-- Underlying neutral E2E plan. -/
  plan : Plan
  deriving DecidableEq, Repr

/-- Receiving-declaration error carrying the refused receiving role, optional sending role,
offending raw sender and problem cause. -/
structure ReceivingIssue where
  /-- Receiving route key. -/
  route : RouteKey
  /-- Refused receiving role identifier (never lost, even on sender-relation failures). -/
  receivingRole : String
  /-- Offending sending role when a relation failed. -/
  sendingRole : Option String
  /-- Affected raw sender when applicable. -/
  sender : Option RawSource
  /-- Exact validation failure cause. -/
  problem : Problem
  deriving DecidableEq, Repr

/-- Validated receiving plan carrying its derived Data-ID table and proof witness. -/
structure ValidatedPlan (rp : ReceivingPlan) where
  /-- Enabled numerical sender IDs. -/
  ids : List Nat
  /-- Proof that neutral validation succeeded. -/
  valid : validate rp.plan = .ok ids

/-- Validate a receiving plan and preserve the receiving role, sending role, offending
sender and reason on every refusal. -/
def validateReceiving (rp : ReceivingPlan) : Except ReceivingIssue (ValidatedPlan rp) :=
  match h : validate rp.plan with
  | .ok ids => .ok ⟨ids, h⟩
  | .error iss =>
    let sending := if iss.role == "receiver" then none else some iss.role
    .error ⟨iss.route, rp.receivingRole, sending, iss.sender, iss.problem⟩

end UPProtocol.Profile.Wires.Identity
