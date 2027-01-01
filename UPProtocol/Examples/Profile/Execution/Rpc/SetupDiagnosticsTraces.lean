-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Examples.Profile.Execution.Rpc.Common

/-!
# Setup refusal and receiving-role diagnostics for `UPProtocol.Thm.Profile.Execution.Rpc`

Kernel-checked ground traces covering named authority refusal, native response setup refusal,
receiving-role setup diagnostics, and misbound tuple diagnostics.
-/

namespace UPProtocol

namespace Profile

namespace Execution

namespace Rpc
open UPProtocol.Execution
open UPProtocol.Execution.Rpc
open UPProtocol.Wires.E2E
open UPProtocol.Examples.Profile.Execution.Rpc.Common

section ServerTraces
open UPProtocol.Wires

private theorem agreement_ok : Native.setup agreement 48 = none := agreementOkWitness.down

set_option maxRecDepth 9000 in
private def setupRefusal (cfg : Option Protection) (why : LocalFailure) : Bool :=
  let m := stepProfile (pBase pProtInv none {protection := cfg}) (.both 101)
    (.act 0 0 .observe)
  m.traffic.isEmpty && (m.slots 0).any fun s =>
    s.request.isNone && s.responseRoute.isNone && !s.sent &&
    s.observed == some (ProfileDelivery.ofUCode .invalidArgument) &&
    s.observedReason == some (.localFailure why)

set_option maxRecDepth 9000 in
open UPProtocol.Profile.Wires.Identity in
/-- The observed setup refusal is the exact role-preserving issue of the response plan. -/
private def roleRefusal (cfg : Protection) (problem : Problem) : Bool :=
  match validateReceiving ⟨cfg.role, cfg.plan⟩ with
  | .error issue =>
    issue.problem == problem && issue.receivingRole == cfg.role && issue.origin == .receiver &&
      issue.affectedSenders == cfg.plan.senders.map Relation.sender &&
      setupRefusal (some cfg) (.receivingRole issue)
  | .ok _ => false

set_option maxRecDepth 9000 in
private def setupConflict (loc : Locality) : Bool := Id.run do
  let q := localPlan loc
  let bad := {q with configured := .name "b"}
  let .bound numbers := bindSource q (rawFields pBare) | return false
  let .error issue := validate bad | return false
  let cfg := {pCfg with plan := q, numbers}
  return (validate q).isOk && issue.problem == .authorityMismatch &&
    issue.role == "receiver" && issue.affectedSenders == [rawFields pBare] &&
    roleRefusal {cfg with plan := bad} .authorityMismatch &&
    setupRefusal (some cfg) .authorityMismatch

set_option maxRecDepth 9000 in
/-- A refused response plan is observed as a receiving-role refusal naming the client role,
the receiver origin, the affected sender and the cause, with no traffic. Disagreement of the
invocation with an internally valid plan is the separate authority mismatch. -/
theorem named_authority_refusal :
    setupConflict .explicitNone = true ∧ setupConflict (.named "c") = true ∧
    setupRefusal none .wireSetup = true ∧
    roleRefusal {pCfg with plan := localPlan .missing} .missingLocality = true ∧
    roleRefusal {pCfg with plan := localPlan (.named "")} .invalidLocality = true ∧
    setupRefusal (some {pCfg with tag := {pTag with client := 2^32}}) .wireSetup = true ∧
    (pBase pProtInv none {protection := some {pCfg with plan := localPlan (.named "b")}}).traffic
      = (pBase pProtInv).traffic ∧ (pBase pProtInv).traffic.length = 1 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

set_option maxRecDepth 9000 in
#guard roleRefusal {pCfg with plan := localPlan (.named "*")} .invalidLocality

set_option maxRecDepth 9000 in
/-- Profile setup of a native response composition on `ctx`. The refused setup leaves no
request, no handoff, no return charge and no ingress debit, and the observation names the typed
cause. -/
private def nativeSetupRefusal (ctx : UPProtocol.Profile.Wires.Native.ProfileContext)
    (cause : UPProtocol.Profile.Wires.Native.IntegritySetupCause) : Bool :=
  let iss : UPProtocol.Profile.Wires.Native.ProfileSetupIssue := ⟨"method","value",cause⟩
  let m := stepProfile (pBase pProtInv none
    {protection := some { pCfg with wire := .native agreement ctx agreement_ok }}) (.both 101)
    (.act 0 0 .observe)
  (Composition.native agreement ctx agreement_ok).setupIssue == some iss &&
    m.traffic.isEmpty && m.returns == {} && m.ingress == {} &&
    (m.slots 0).any fun s => s.request.isNone && !s.sent &&
      s.localFailure == some (.nativeSetup iss) &&
      s.observedReason == some (.localFailure (.nativeSetup iss))

set_option maxRecDepth 9000 in
/-- A direct writer below the reader level and an identifier outside the private-use range
are refused at setup with their typed causes and zero traffic. The valid `context19` still
submits its request (`req~ssr-integrity-lower-writer-refused~1`,
`req~ssr-e2e-native-identifier-refused~1`). -/
theorem native_response_setup_refused :
    nativeSetupRefusal { context19 with otherWriters := [some 0] }
      (.insufficientDirectWriter 2 0) = true ∧
    nativeSetupRefusal { context19 with otherWriters := [some 1] }
      (.insufficientDirectWriter 2 1) = true ∧
    nativeSetupRefusal { context19 with record.identifier := 0 } (.identifierRange 0) = true ∧
    (Composition.native agreement context19 agreement_ok).setupIssue = none ∧
    nativeCall.traffic.length = 1 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

-- The same causes come from the full `setupNativeProfile`, neutral setup included.
set_option maxRecDepth 9000 in
#guard UPProtocol.Profile.Wires.Native.setupNativeProfile
  { context19 with otherWriters := [some 0] } agreement 48 ==
    some ⟨"method","value",.insufficientDirectWriter 2 0⟩

set_option maxRecDepth 9000 in
#guard UPProtocol.Profile.Wires.Native.setupNativeProfile
  { context19 with otherWriters := [some 1] } agreement 48 ==
    some ⟨"method","value",.insufficientDirectWriter 2 1⟩

set_option maxRecDepth 9000 in
#guard UPProtocol.Profile.Wires.Native.setupNativeProfile
  { context19 with record.identifier := 0 } agreement 48 ==
    some ⟨"method","value",.identifierRange 0⟩

set_option maxRecDepth 9000 in
#guard UPProtocol.Profile.Wires.Native.setupNativeProfile context19 agreement 48 == none

set_option maxRecDepth 9000 in
private def roleKey (loc : Locality) : RouteKey := { pPlan.key with locality := loc }

set_option maxRecDepth 9000 in
/-- A sending relation without a locality declaration. -/
private def relationFault : Plan :=
  ⟨pPlan.key,[⟨"server",rawFields pBare,roleKey .missing,.name "b"⟩],.name "b"⟩

set_option maxRecDepth 9000 in
/-- One receiver configuration fault shared by two empty-authority senders. -/
private def sharedFault : Plan :=
  ⟨pPlan.key,[⟨"server",rawFields pBare,pPlan.key,.name "b"⟩,
    ⟨"backup",rawFields { pBare with service := 8 },pPlan.key,.name "b"⟩],.name "c"⟩

set_option maxRecDepth 9000 in
/-- A sender whose canonical locality differs from the receiver's. -/
private def localityClash : Plan :=
  ⟨pPlan.key,[⟨"server",rawFields pBare,roleKey (.named "other"),.name "other"⟩],.name "b"⟩

set_option maxRecDepth 9000 in
open UPProtocol.Profile.Wires.Identity in
/-- The observed refusal is the receiving-role issue naming the client role, the origin, any
sending role and every affected sender, with zero traffic. -/
private def roleSetup (q : Plan) (problem : Problem) (origin : IssueOrigin)
    (affected : List RawSource) : Bool :=
  match validateReceiving ⟨"client", q⟩ with
  | .error i =>
    i.problem == problem && i.origin == origin && i.receivingRole == "client" &&
      i.sendingRole == origin.sendingRole && i.affectedSenders == affected &&
      setupRefusal (some {pCfg with plan := q}) (.receivingRole i)
  | .ok _ => false

set_option maxRecDepth 9000 in
/-- RPC client setup keeps the receiving-role diagnostic for a relation fault, a shared fault
over two senders and a canonical locality conflict, each with zero traffic. The valid plan
submits once (`req~ssr-e2e-receiving-role-refusal-role-named~1`,
`req~ssr-e2e-receiving-role-refusal-sender-named~2`,
`req~ssr-e2e-receiving-contexts-refusal-named~1`). -/
theorem receiving_role_setup_diagnostics :
    roleSetup relationFault .missingLocality (.senderRelation "server") [rawFields pBare] ∧
    roleSetup sharedFault .authorityMismatch .receiver
      [rawFields pBare, rawFields { pBare with service := 8 }] ∧
    roleSetup localityClash .localityConflict (.senderRelation "server") [rawFields pBare] ∧
    (pBase pProtInv).traffic.length = 1 := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

set_option maxRecDepth 9000 in
/-- The single-sender response plan of the protected call, bound to resource 1. -/
private def singlePlan : Plan :=
  ⟨pPlan.key,[⟨"server",rawFields pBare,pPlan.key,.name "b"⟩],.name "b"⟩

set_option maxRecDepth 9000 in
/-- RD7: only the receiver's declaration is bound to resource 2; the sender keeps resource 1. -/
private def receiverResource2 : Plan := { singlePlan with key.resource := 2 }

set_option maxRecDepth 9000 in
/-- An illegal fixed sink on a response route shared by two empty-authority senders. -/
private def sinkKey : RouteKey := { pPlan.key with sink := some (rawFields pSrc) }

set_option maxRecDepth 9000 in
private def responseSink : Plan :=
  ⟨sinkKey,[⟨"server",rawFields pBare,sinkKey,.name "b"⟩,
    ⟨"backup",rawFields { pBare with service := 8 },sinkKey,.name "b"⟩],.name "b"⟩

set_option maxRecDepth 9000 in
/-- An internally consistent two-sender plan for resource 2, which a resource-1 call cannot
use. -/
private def key2 : RouteKey := { pPlan.key with resource := 2 }

set_option maxRecDepth 9000 in
private def bare2 : Uri := { pBare with resource := 2 }

set_option maxRecDepth 9000 in
private def plan2 : Plan :=
  ⟨key2,[⟨"server",rawFields bare2,key2,.name "b"⟩,
    ⟨"backup",rawFields { bare2 with service := 8 },key2,.name "b"⟩],.name "b"⟩

set_option maxRecDepth 9000 in
/-- Invoke, submit and observe with the plan bound under the nondefault role `clientA`. The
refusal names the expected issue, leaves no request or route and moves no traffic, return
charge or ingress debit. -/
private def misboundObserved (q : Plan) (issue : UPProtocol.Profile.Wires.Identity.ReceivingIssue) :
    Bool :=
  let cfg := { pCfg with role := "clientA", plan := q }
  let m := stepProfile (pBase pProtInv none {protection := some cfg}) (.both 101)
    (.act 0 0 .observe)
  setupRefusal (some cfg) (.receivingRole issue) && m.returns == {} && m.ingress == {}

set_option maxRecDepth 9000 in
open UPProtocol.Profile.Wires.Identity in
/-- The validated issue of `q` under `clientA`, checked field by field and then observed. -/
private def misboundSetup (q : Plan) (problem : Problem) (origin : IssueOrigin)
    (affected : List RawSource) : Bool :=
  match validateReceiving ⟨"clientA", q⟩ with
  | .error i =>
    i.problem == problem && i.origin == origin && i.receivingRole == "clientA" &&
      i.sendingRole == origin.sendingRole && i.affectedSenders == affected &&
      misboundObserved q i
  | .ok _ => false

set_option maxRecDepth 9000 in
/-- A declaration bound to another tuple keeps its named diagnostic through invoke, submit and
observe, with zero traffic. The receiver bound to resource 2 is a `routeMismatch` naming
`clientA`, the sending role `server` and its sender. An illegal response sink is an
`invalidTuple` naming both senders. An internally valid resource-2 plan supplied to the
resource-1 call is the named `tupleIssue`, a `routeMismatch` naming `clientA` and both senders.
The correctly bound control submits once (`req~ssr-e2e-receiving-role-refusal-role-named~1`,
`req~ssr-e2e-receiving-role-refusal-sender-named~2`). -/
theorem misbound_receiving_setup_diagnostics :
    misboundSetup receiverResource2 .routeMismatch (.senderRelation "server")
      [rawFields pBare] ∧
    misboundSetup responseSink .invalidTuple .receiver
      [rawFields pBare, rawFields { pBare with service := 8 }] ∧
    (UPProtocol.Profile.Wires.Identity.validateReceiving ⟨"clientA", plan2⟩).toOption.isSome ∧
    misboundObserved plan2
      ⟨key2, "clientA", none, some (rawFields bare2), .routeMismatch, .receiver,
        [rawFields bare2, rawFields { bare2 with service := 8 }]⟩ ∧
    (pBase pProtInv none
      {protection := some { pCfg with role := "clientA", plan := singlePlan }}).traffic.length
      = 1 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

set_option maxRecDepth 9000 in
#guard tupleIssue { pCfg with role := "clientA", plan := plan2 } ==
  ⟨key2, "clientA", none, some (rawFields bare2), .routeMismatch, .receiver,
    [rawFields bare2, rawFields { bare2 with service := 8 }]⟩

end ServerTraces

end Rpc

end Execution

end Profile

end UPProtocol
