-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Examples.Profile.Execution.Rpc.Common

/-!
# Route conservation and client authority setup traces for `UPProtocol.Thm.Profile.Execution.Rpc`

Kernel-checked ground traces covering tied source presentations, distinct tied routes,
client authority agreement, and response route fault conservation.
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

set_option maxRecDepth 9000 in
private def sameRoute (m : ProfileSystem) (ev : ArrivalEvidence) (c : ClientRefusalCause) :
    Bool :=
  let bare := {ev with rawSource := pBare, response := {ev.response with source := pBare}}
  let full := {ev with rawSource := pBare}
  let a := sendTo m bare
  let b := sendTo a full 103
  (m.slots 0).any fun s => s.request.any fun r =>
    r.method == pMeth && checkTenureTie (m.slots 0) 0 bare == .tied r &&
    checkTenureTie (a.slots 0) 0 full == .tied r &&
    a.routeFaults pMeth (.client c) == 1 && b.routeFaults pMeth (.client c) == 2 &&
    b.routeFaults pBare (.client c) == 0 && b.ingress.totalClientRefusals == 2 &&
    b.returns.next == 2 && pOutcome b == none

set_option maxRecDepth 9000 in
/-- A bare and a locally qualified view of one raw sender charge one method, both on
a membership miss and on a reader failure after a successful membership check. -/
theorem tied_source_presentations :
    let q := {pPlan with senders := [⟨"server",rawFields pBare,pPlan.key,.name "b"⟩]}
    let d := rpcBytes .response 64 91 true
    let cfg := {pCfg with plan := q, wire := .serialized d}
    let ev := {pOk with response := {pAns with body := none}
                        outer := some (.serialized d.outer (pReply 0 0 0 [1]) false)}
    sameRoute (pBase pProtInv) {pOk with ageRead := .separate none} .undeclaredSource = true ∧
    sameRoute (pBase pProtInv none {protection := some cfg}) ev .allocationFailed = true := by
  decide +kernel

set_option maxRecDepth 9000 in
/-- Two calls see the same empty source. Their distinct submitted methods each receive
their own membership debit, with no shared debit under the bare source. -/
theorem distinct_tied_routes :
    let u := {pMeth with host := "c"}
    let k := {pPlan.key with locality := .named "c"}
    let q : Plan := ⟨k,[⟨"other",rawFields u,k,.name "c"⟩],.name "c"⟩
    (match bindSource q (rawFields u) with
    | .bound ns =>
      let cfg := {pCfg with method := u, plan := q, numbers := ns}
      let inv := {pProtInv with method := u, localAuthority := "c"}
      let m := stepInstant (pBase pProtInv) (.both 101)
        [.invoke 1 inv none {protection := some cfg},.act 1 1 (.submit .ok)]
      let e := {pOk with response := {pAns with source := pBare},rawSource := pBare}
      let f := {e with response := {e.response with reqid := 2,id := 5}}
      let a := stepInstant m (.both 103) [.deliver 0 0 e,.deliver 1 1 f]
      m.traffic.map Request.method == [pMeth,u] && a.ingress.undeclaredSource == 2 &&
      faultObservation a pBare (.client .undeclaredSource) == 0 &&
      faultObservation a pMeth (.client .undeclaredSource) == 1 &&
      faultObservation a u (.client .undeclaredSource) == 1
    | _ => false) = true := by decide +kernel

set_option maxRecDepth 9000 in
private def localCall (name : String) : Bool :=
  let q := localPlan (.named name)
  match bindSource q (rawFields pBare) with
  | .bound ns =>
    let cfg := {pCfg with plan := q,numbers := ns}
    let m := pBase pProtInv none {protection := some cfg}
    let ev := {pEv pAns (pReply 0 0 0 [1] pTag ns.expected) with rawSource := pBare}
    let a := sendTo m ev
    if name == "b" then
      deriveID q.key (rawFields pMeth) == some ns.expected && m.traffic.length == 1 &&
      pOutcome a == pDelivOk && a.ingress.totalClientRefusals == 0
    else
      deriveID q.key (rawFields pMeth) != some ns.expected && m.traffic.isEmpty &&
      (m.slots 0).bind ProfileSlot.request == none &&
      (m.slots 0).bind ProfileSlot.localFailure == some .authorityMismatch &&
      pOutcome m == some (.delivered (ProfileDelivery.ofUCode .invalidArgument)) &&
      pOutcome a == pOutcome m && a.ingress.lateResponses == 1
  | _ => false

set_option maxRecDepth 9000 in
/-- An internally valid sender plan cannot give an empty sender a second authority.
Explicit-only declarations are exempt. Absence agrees only with explicit none. -/
theorem client_authority_setup :
    localCall "b" = true ∧ localCall "c" = true ∧
    clientAuthorityAgrees "c" pPlan = true ∧
    clientAuthorityAgrees "" (localPlan .explicitNone) = true ∧
    clientAuthorityAgrees "b" (localPlan .explicitNone) = false ∧
    clientAuthorityAgrees "" (localPlan (.named "b")) = false := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

set_option maxRecDepth 9000 in
#guard !clientAuthorityAgrees "*" (localPlan .explicitNone)

set_option maxRecDepth 9000 in
#guard clientAuthorityAgrees "[2001:db8::1]" (localPlan (.named "[2001:0db8:0:0:0:0:0:1]"))

set_option maxRecDepth 9000 in
private def localConfig (host : String) (bare declared : Bool) (tag : RequestTag) :
    Option Protection := do
  let full := {pBare with host}
  let src := if declared then pBare else full
  let key := {pPlan.key with locality := .named host}
  let plan : Plan := ⟨key,[⟨"server",rawFields src,key,.name host⟩],.name host⟩
  let .bound numbers := bindSource plan (rawFields src) | none
  return {pCfg with method := if bare then pBare else full, plan, numbers, tag
                    wire := .serialized (rpcBytes .response 64 64 true)}

set_option maxRecDepth 9000 in
private def refusedFrame (cfg : Protection) (id : Nat) : ArrivalEvidence :=
  let packet := pReply 0 0 0 [1] cfg.tag cfg.numbers.expected
  {pOk with rawSource := pBare
            response := {pAns with source := pBare, body := none, reqid := id, id := id + 1}
            outer := some (.serialized 0xf001 packet false)}

set_option maxRecDepth 9000 in
private def checkedCharge (m : ProfileSystem) (i : Nat) (gen : Nat) (ev : ArrivalEvidence) :
    Option Rpc.Charge := do
  let s ← m.slots i
  let r ← s.request
  let cfg ← s.binding.protection
  guard (checkTenureTie (some s) gen ev == .tied r)
  let .serialized d := cfg.wire | none
  let some (.serialized enc bs ready) := ev.outer | none
  let j := UPProtocol.Profile.Wires.Serialized.receiveReplyArbitrated
    (wireClient s r cfg) (responseTie s gen ev) d
    ⟨bs,rawFields ev.rawSource,ev.response.code,enc,true⟩
    ⟨some 102,some 101,some 10,true⟩ ready
  j.charge

set_option maxRecDepth 9000 in
private def responsePair (declared samePlan : Bool) : Bool := Id.run do
  let u := if samePlan then pMeth else {pMeth with host := "c"}
  let some a := localConfig "b" true declared pTag | return false
  let some b := localConfig u.host (!samePlan) declared ⟨9,⟨17,4⟩⟩ | return false
  let i := {pProtInv with method := pBare}
  let j := {pProtInv with method := b.method, localAuthority := u.host}
  let m := stepInstant {} (.both 100)
    [.invoke 0 i none {protection := some a}, .act 0 0 (.submit .ok),
     .invoke 1 j none {protection := some b}, .act 1 1 (.submit .ok)]
  let e := refusedFrame a 0
  let f := refusedFrame b 2
  let some x := checkedCharge m 0 0 e | return false
  let some y := checkedCharge m 1 1 f | return false
  let wire := Rpc.postTo (Rpc.postTo (fun _ _ _ => 0) a.plan x) b.plan y
  let why := if declared then Rpc.Failure.allocationFailed else .membership
  let c := if declared then ClientRefusalCause.allocationFailed else .undeclaredSource
  let t := stepInstant m (.both 102) [.deliver 0 0 e, .deliver 1 1 f]
  let total := if samePlan then 2 else 1
  let agrees := fun method plan =>
    t.responseFaults ⟨method, some plan⟩ c == total &&
    wire plan plan.key (Rpc.counterFor why) == total &&
    faultObservation t method (.client c) == total
  return (a.plan == b.plan) == samePlan && (a.numbers == b.numbers) == samePlan &&
    x == Rpc.debit a.plan.key why && y == Rpc.debit b.plan.key why &&
    m.traffic.map Request.method == [pBare, if samePlan then pMeth else pBare] &&
    agrees pMeth a.plan && agrees u b.plan && t.routeFaults pBare (.client c) == 0 &&
    t.ingress.totalClientRefusals == 2 && c.count t.ingress == 2 &&
    t.returns.charged == [(1,.client pBare 3),(0,.client pBare 1)]

set_option maxRecDepth 9000 in
/-- Two bare requests to b and c select distinct plans. Bare and qualified requests to b
share one plan. Both cases use the actual wire charges for the same two received frames. -/
theorem response_route_conservation :
    responsePair false false = true ∧ responsePair true false = true ∧
    responsePair false true = true ∧ responsePair true true = true := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

end ServerTraces

end Rpc

end Execution

end Profile

end UPProtocol
