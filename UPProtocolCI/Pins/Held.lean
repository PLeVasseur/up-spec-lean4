import UPProtocol.Examples.Execution
import UPProtocol.Examples.Profile
import UPProtocol.Examples.Safety
import UPProtocol.Examples.Transport
import UPProtocol.Examples.Wires
import UPProtocol.Spec.Execution.Carrier
import UPProtocol.Spec.Execution.Discovery
import UPProtocol.Spec.Execution.Rpc
import UPProtocol.Spec.Execution.Subscription
import UPProtocol.Spec.Profile.Execution.Rpc
import UPProtocol.Spec.Profile.Transport.Owned
import UPProtocol.Spec.Safety.ProtectedTopic
import UPProtocol.Spec.Safety.Startup
import UPProtocol.Spec.Transport.Bindings
import UPProtocol.Spec.Transport.Classic
import UPProtocol.Spec.Transport.Message
import UPProtocol.Spec.Transport.Translator
import UPProtocol.Thm.Execution.Discovery
import UPProtocol.Thm.Execution.Service
import UPProtocol.Thm.Execution.Subscription
import UPProtocol.Thm.Profile.Transport.ReturnBank
import UPProtocol.Thm.Safety.Startup
import UPProtocol.Thm.Transport.Classic
import UPProtocol.Thm.Transport.SomeIp
import UPProtocol.Thm.Wires.Lease
import UPProtocol.Thm.Wires.Rpc
import UPProtocol.Thm.Wires.Serialized

/-!
# UPProtocolCI.Pins.Held

Wave 0A held-behaviour pins (Council #3 R2 condition C-2, seats 2/3/4).

Covers 94 declarations: the 77 Seat-2 held-cluster declarations in Wave 0B-edited Spec files
(24 clusters, 94 pairs, incl. HOLD-POL-01 `Execution.Discovery.allowed` and HOLD-SC-04
`Transport.SomeIp.reversePreflight`) united with the 76 Council #2-governed declarations in
those files.
Each pin is a baseline `#guard` copied verbatim from the UPProtocol suites with its namespace,
`open` context and private fixtures; the call-graph distance from the guard to the pinned
declaration is recorded per pin. Wave 0A v2 (Condition C-5 closure C5-04) adds behavioural pins
P091 to P109 for the targets whose v1 pins only reached a dead branch: `Safety.attemptMember`,
`Profile.Execution.Rpc.deliverIngress`, `serverComplete`, `ProfileSystem.freshAnswerId`,
`Transport.SomeIp.receiveEvent`, `eventMessage`, `applySdResult`, `Execution.Discovery.returning`,
`Execution.Subscription.applyPeer`, `reset` and `settleStop`, plus the HOLD-SC-04 refusal
precedence of `Transport.SomeIp.reversePreflight`. P106 to P109 add
`Execution.Discovery.retryScope`, `Entry.writerOutranks`, `Execution.Subscription.retry`,
`decisionTime` and `Wires.Rpc.Packet.outer`, which the v2 dynamic execution map found unexecuted by
every v1 pin. Each v2 pin calls its target with inputs that reach the pinned branch and checks an
observable result. For every one of these targets, each recorded live target mutation is killed by
at least one of its v2 pins (WAVE0A-V2-GUARD-MANIFEST).
Survivor guards whose target is held or governed follow, each tagged with its SRW id. Every
Wave 0B commit must leave this file green and unchanged.
-/

/-! #### P001 pins `Execution.Subscription.Policy.rpcDeadline` d=1;
`Execution.Subscription.Policy.timeout` d=2; `Execution.Subscription.encodeCall` d=0.
Clusters: HOLD-FQ-11, HOLD-POL-03. Source `UPProtocol/Examples/Execution.lean:392`
(verbatim). -/
namespace UPProtocol.Execution.Examples.Directory.CIHeldP001
open Subscription
#guard ((run {} [.join 1 {}]).calls.filterMap (encodeCall { peerInstance := 2 })).map Relay.sink =
  [⟨"b", 0, 2, 4, 1⟩]
end UPProtocol.Execution.Examples.Directory.CIHeldP001

/-! #### P002 pins `Execution.Subscription.relay` d=0; `Execution.Subscription.validTTL` d=1.
Clusters: HOLD-FQ-11, HOLD-POL-03. Source `UPProtocol/Examples/Execution.lean:401`
(verbatim). -/
namespace UPProtocol.Execution.Examples.Directory.CIHeldP002
open Subscription
private def topic : Uri := ⟨"b", 7, 1, 1, 32768⟩
#guard (relay .v4 "a" 0 1 topic .start {}).isNone
end UPProtocol.Execution.Examples.Directory.CIHeldP002

/-! #### P003 pins `Execution.Subscription.relay` d=0; `Execution.Subscription.validTTL` d=1.
Clusters: HOLD-FQ-11, HOLD-POL-03. Source `UPProtocol/Examples/Execution.lean:402`
(verbatim). -/
namespace UPProtocol.Execution.Examples.Directory.CIHeldP003
open Subscription
private def topic : Uri := ⟨"b", 7, 1, 1, 32768⟩
#guard (relay .v3 "a" 1 0 topic .start {}).isNone
end UPProtocol.Execution.Examples.Directory.CIHeldP003

/-! #### P004 pins `Execution.Subscription.Policy` d=0. Clusters: HOLD-POL-03. Source
`UPProtocol/Examples/Execution.lean:440` (verbatim). -/
namespace UPProtocol.Execution.Examples.Directory.CIHeldP004
open Subscription
private def v3Policy : Policy := { version := .v3 }
#guard (run v3Policy [.watch 1]).observers = [1]
end UPProtocol.Execution.Examples.Directory.CIHeldP004

/-! #### P005 pins `Execution.Subscription.wireSends` d=0. Clusters: (governed only). Source
`UPProtocol/Examples/Execution.lean:443` (verbatim). -/
namespace UPProtocol.Execution.Examples.Directory.CIHeldP005
open Subscription
#guard wireSends (run {} [.join 1 {}]) = [0] && sends (run {} [.join 1 {}]) = [(.start, 0)]
end UPProtocol.Execution.Examples.Directory.CIHeldP005

/-! #### P006 pins `Execution.Subscription.wireSends` d=0. Clusters: (governed only). Source
`UPProtocol/Examples/Execution.lean:445` (verbatim). -/
namespace UPProtocol.Execution.Examples.Directory.CIHeldP006
open Subscription
private def zeroPeer : Policy := { peerInstance := 0, localInstance := 0 }
#guard wireSends (run zeroPeer [.join 1 {}]) = []
end UPProtocol.Execution.Examples.Directory.CIHeldP006

/-! #### P007 pins `Execution.Discovery.Site` d=0. Clusters: HOLD-FQ-05. Source
`UPProtocol/Examples/Execution.lean:518` (verbatim). -/
namespace UPProtocol.Execution.Examples.Search.CIHeldP007
open Discovery
private def method : Uri := ⟨"b", 7, 1, 1, 1⟩
private def here : Host := ⟨"b", by decide⟩
private def above : Host := ⟨"root", by decide⟩
private def site : Site := { host := here, parent := some above }
private def query : Query :=
  { site, policy := fun _ => .visible, method := .find, pattern := some ⟨"*", 7, 65535, 255, 0⟩
    recursive := true, permitted := true, level := 1, ttl := 500 }
#guard stub query = none
end UPProtocol.Execution.Examples.Search.CIHeldP007

/-! #### P008 pins `Execution.Discovery.Site` d=0. Clusters: HOLD-FQ-05. Source
`UPProtocol/Examples/Execution.lean:525` (verbatim). -/
namespace UPProtocol.Execution.Examples.Search.CIHeldP008
open Discovery
private def method : Uri := ⟨"b", 7, 1, 1, 1⟩
private def here : Host := ⟨"b", by decide⟩
private def above : Host := ⟨"root", by decide⟩
private def site : Site := { host := here, parent := some above }
private def query : Query :=
  { site, policy := fun _ => .visible, method := .find, pattern := some ⟨"*", 7, 65535, 255, 0⟩
    recursive := true, permitted := true, level := 1, ttl := 500 }
#guard stub { query with pattern := none } = some .invalidArgument
end UPProtocol.Execution.Examples.Search.CIHeldP008

/-! #### P009 pins `Execution.Discovery.Registry.commit` d=1; `Execution.Discovery.replicate` d=0;
`Execution.Discovery.validateBatch` d=1. Clusters: (governed only). Source
`UPProtocol/Examples/Execution.lean:543` (verbatim). -/
namespace UPProtocol.Execution.Examples.Search.CIHeldP009
open Discovery
private def topic : Uri := ⟨"b", 7, 1, 1, 32768⟩
private def here : Host := ⟨"b", by decide⟩
private def above : Host := ⟨"root", by decide⟩
private def site : Site := { host := here, parent := some above }
private def record : Topic :=
  ⟨topic, 32768, "Speed", "SpeedV1", ["front"], some 1, 4294967295⟩
private def writer : Writer := ⟨7, ["b"], true, false⟩
private def db : Registry := { site }
#guard (replicate true { writer with directChild := false } 10 none [.put record] db).1.toOption =
  none
end UPProtocol.Execution.Examples.Search.CIHeldP009

/-! #### P010 pins `Execution.Discovery.beginSync` d=0; `Execution.Discovery.resync` d=0. Clusters:
HOLD-R2-EXE-11. Source `UPProtocol/Examples/Execution.lean:558` (verbatim). -/
namespace UPProtocol.Execution.Examples.Search.CIHeldP010
open Discovery
private def topic : Uri := ⟨"b", 7, 1, 1, 32768⟩
private def here : Host := ⟨"b", by decide⟩
private def above : Host := ⟨"root", by decide⟩
private def site : Site := { host := here, parent := some above }
private def record : Topic :=
  ⟨topic, 32768, "Speed", "SpeedV1", ["front"], some 1, 4294967295⟩
private def db : Registry := { site }
private def sync := beginSync db 7 ⟨"leaf", by decide⟩ topic
private def later := { db with next := fun _ => 9 }
#guard (resync true sync 8 later (.success sync [record] true 8)).upward.length = 1
end UPProtocol.Execution.Examples.Search.CIHeldP010

/-! #### P011 pins `Execution.Discovery.beginSync` d=0; `Execution.Discovery.resync` d=0. Clusters:
HOLD-R2-EXE-11. Source `UPProtocol/Examples/Execution.lean:559` (verbatim). -/
namespace UPProtocol.Execution.Examples.Search.CIHeldP011
open Discovery
private def topic : Uri := ⟨"b", 7, 1, 1, 32768⟩
private def here : Host := ⟨"b", by decide⟩
private def above : Host := ⟨"root", by decide⟩
private def site : Site := { host := here, parent := some above }
private def record : Topic :=
  ⟨topic, 32768, "Speed", "SpeedV1", ["front"], some 1, 4294967295⟩
private def db : Registry := { site }
private def sync := beginSync db 7 ⟨"leaf", by decide⟩ topic
private def later := { db with next := fun _ => 9 }
#guard (resync false sync 8 later (.success sync [record] true 8)).upward = []
end UPProtocol.Execution.Examples.Search.CIHeldP011

/-! #### P012 pins `Execution.Discovery.Registry.commit` d=1; `Execution.Discovery.replicate` d=0;
`Execution.Discovery.validateBatch` d=1. Clusters: (governed only). Source
`UPProtocol/Examples/Execution.lean:567` (verbatim). -/
namespace UPProtocol.Execution.Examples.Search.CIHeldP012
open Discovery
private def topic : Uri := ⟨"b", 7, 1, 1, 32768⟩
private def here : Host := ⟨"b", by decide⟩
private def above : Host := ⟨"root", by decide⟩
private def site : Site := { host := here, parent := some above }
private def record : Topic :=
  ⟨topic, 32768, "Speed", "SpeedV1", ["front"], some 1, 4294967295⟩
private def writer : Writer := ⟨7, ["b"], true, false⟩
private def db : Registry := { site }
#guard (replicate true writer 0 none [.put { record with ttl := 1 }] db).2.rows.filter
  (current 1000) = []
end UPProtocol.Execution.Examples.Search.CIHeldP012

/-! #### P013 pins `Execution.Discovery.bestForKey` d=1; `Execution.Discovery.branchRows` d=2;
`Execution.Discovery.upwardCandidates` d=1; `Execution.Discovery.upwardWinner` d=0.
Clusters: HOLD-FQ-05. Source `UPProtocol/Examples/Execution.lean:679` (verbatim). -/
namespace UPProtocol.Execution.Examples.CIHeldP013
private def upTopic : Uri := ⟨"ecu1", 0x8123, 1, 2, 0x8000⟩
private def upRec (perm : UInt32) : Discovery.Topic :=
  ⟨upTopic, 0x8000, "A", "Msg", [], some perm, 60⟩
private def upSite : Discovery.Site :=
  { host := ⟨"ecu1", by decide⟩, parent := some ⟨"domain", by decide⟩
    priority := fun w => if w == 2 then 1 else 0 }
private def upParentCache :=
  Discovery.fromParent 0 0 5000 (.topic (upRec 1)) .parentCached 0 0 (some 5000) 99
#guard Discovery.upwardWinner upSite 100 upTopic [upParentCache] == none
end UPProtocol.Execution.Examples.CIHeldP013

/-! #### P014 pins `Profile.Transport.ReturnBank.provisionEndpoints` d=0. Clusters: (governed only).
Source `UPProtocol/Examples/Profile.lean:372` (verbatim). -/
namespace UPProtocol.Profile.Examples.CIHeldP014
open UPProtocol.Transport
open UPProtocol.Profile.Transport.Metadata
open UPProtocol.Profile.Transport.Routes
open UPProtocol.Profile.Transport.Owned
open UPProtocol.Profile.Transport.ZeroCopy
open UPProtocol.Profile.Transport.LoLa
open UPProtocol.Profile.Transport.Iceoryx2
open UPProtocol.Profile.Transport.ReturnBank
private def okProv : EndpointProvision :=
  { activeEndpoints := 1, extraEndpoints := 4, routeBudgets := [(1, 1), (2, 1)],
    aggregateH := 2, bounds := ⟨2, 3, 3⟩, subStorage := 10, retStorage := 15 }
#guard (provisionEndpoints okProv).isOk
end UPProtocol.Profile.Examples.CIHeldP014

/-! #### P015 pins `Profile.Execution.Rpc.ProfileSystem.freshAnswerId` d=3;
`Profile.Execution.Rpc.beginProfileCall` d=1; `Profile.Execution.Rpc.deliverIngress` d=1;
`Profile.Execution.Rpc.serverComplete` d=1; `Profile.Execution.Rpc.setupResponseRoute` d=2.
Clusters: HOLD-R2-PRO-08, HOLD-R2-PRO-11. Source `UPProtocol/Examples/Profile.lean:768`
(verbatim). -/
namespace UPProtocol.Profile.Examples.CIHeldP015
open UPProtocol.Transport
open UPProtocol.Profile.Transport.Metadata
open UPProtocol.Profile.Transport.Routes
open UPProtocol.Profile.Transport.Owned
open UPProtocol.Profile.Transport.ZeroCopy
open UPProtocol.Profile.Transport.LoLa
open UPProtocol.Profile.Transport.Iceoryx2
open UPProtocol.Profile.Transport.ReturnBank
open UPProtocol.Wires
open UPProtocol.Wires.E2E
open UPProtocol.Profile.Wires.Identity
open UPProtocol.Profile.Wires.Sender
open UPProtocol.Profile.Wires.Rpc
open UPProtocol.Profile.Wires.Serialized
open UPProtocol.Profile.Wires.Native
open UPProtocol.Execution
open UPProtocol.Execution.Rpc
open UPProtocol.Profile.Execution.Rpc
private def rpcMethodUri : UPProtocol.Execution.Uri :=
  { host := "srv", service := 1, instanceId := 1, major := 1, resource := 1 }
private def rpcCallerUri : UPProtocol.Execution.Uri :=
  { host := "cli", service := 2, instanceId := 1, major := 1, resource := 0 }
private def protInv : Invocation :=
  { method := rpcMethodUri, source := rpcCallerUri, micros := 10000, protectedRoute := true }
private def rpcCodec (k : Kind) : Serialized.Composition UPProtocol.Wires.Bytes :=
  let dep : UPProtocol.Wires.Rpc.Deployment := ⟨none, [(0xf001, ⟨0xf002, 2, 1, none, none⟩)]⟩
  { inner := Serialized.bytesContract ⟨.raw, 0xf002, 1, false, false⟩, deployment := dep,
    outer := 0xf001, kind := k, maxExtent := 80, routeBound := 80,
    policy := ⟨dep, [(0xf001, 80)], []⟩ }
private def responsePlan : Plan :=
  let k : RouteKey := ⟨.response, 1, none, .explicitNone⟩
  ⟨k, [⟨"srv", rawFields rpcMethodUri, k, .unconfigured⟩], .unconfigured⟩
private def responseIDs : Numbers :=
  match bindSource responsePlan (rawFields rpcMethodUri) with
  | .bound ns => ns
  | _ => ⟨0, []⟩
private def requestKey : RouteKey := ⟨.request, 1, some (rawFields rpcMethodUri), .explicitNone⟩
private def callerID := (deriveID requestKey (rawFields rpcCallerUri)).getD 0
private def requestBytes : UPProtocol.Wires.Bytes :=
  let sender : E2E.Sender := ⟨.ofNat 32 callerID, 10, 11, 1, false⟩
  (Serialized.sendProtected (rpcCodec .request) sender [1] true).2.toOption.getD []
private def requestTag : RequestTag := ⟨callerID, stamp requestBytes⟩
private def rpcBinding : Binding :=
  { protection := some ⟨rpcMethodUri, "client", responsePlan, responseIDs, requestTag,
      .serialized (rpcCodec .response)⟩ }
private def sysA14_1 := runProfile [
  (ClockSample.both 100, .invoke false protInv none rpcBinding),
  (ClockSample.both 100, .act false 0 (.submit .ok))
]
private def sTimeoutAfterAbandon :=
  stepProfile sysA14_1 (ClockSample.both 111) (.act false 0 (.abandon { ready := [.request] }))
#guard (sTimeoutAfterAbandon.slots false).bind ProfileSlot.outcome =
  some (.delivered (ProfileDelivery.ofUCode .deadlineExceeded))
end UPProtocol.Profile.Examples.CIHeldP015

/-! #### P016 pins `Profile.Execution.Rpc.ProfileSystem.freshAnswerId` d=3;
`Profile.Execution.Rpc.beginProfileCall` d=1; `Profile.Execution.Rpc.deliverIngress` d=1;
`Profile.Execution.Rpc.serverComplete` d=1; `Profile.Execution.Rpc.setupResponseRoute` d=2.
Clusters: HOLD-R2-PRO-08, HOLD-R2-PRO-11. Source `UPProtocol/Examples/Profile.lean:770`
(verbatim). -/
namespace UPProtocol.Profile.Examples.CIHeldP016
open UPProtocol.Transport
open UPProtocol.Profile.Transport.Metadata
open UPProtocol.Profile.Transport.Routes
open UPProtocol.Profile.Transport.Owned
open UPProtocol.Profile.Transport.ZeroCopy
open UPProtocol.Profile.Transport.LoLa
open UPProtocol.Profile.Transport.Iceoryx2
open UPProtocol.Profile.Transport.ReturnBank
open UPProtocol.Wires
open UPProtocol.Wires.E2E
open UPProtocol.Profile.Wires.Identity
open UPProtocol.Profile.Wires.Sender
open UPProtocol.Profile.Wires.Rpc
open UPProtocol.Profile.Wires.Serialized
open UPProtocol.Profile.Wires.Native
open UPProtocol.Execution
open UPProtocol.Execution.Rpc
open UPProtocol.Profile.Execution.Rpc
private def rpcMethodUri : UPProtocol.Execution.Uri :=
  { host := "srv", service := 1, instanceId := 1, major := 1, resource := 1 }
private def rpcCallerUri : UPProtocol.Execution.Uri :=
  { host := "cli", service := 2, instanceId := 1, major := 1, resource := 0 }
private def protInv : Invocation :=
  { method := rpcMethodUri, source := rpcCallerUri, micros := 10000, protectedRoute := true }
private def rpcCodec (k : Kind) : Serialized.Composition UPProtocol.Wires.Bytes :=
  let dep : UPProtocol.Wires.Rpc.Deployment := ⟨none, [(0xf001, ⟨0xf002, 2, 1, none, none⟩)]⟩
  { inner := Serialized.bytesContract ⟨.raw, 0xf002, 1, false, false⟩, deployment := dep,
    outer := 0xf001, kind := k, maxExtent := 80, routeBound := 80,
    policy := ⟨dep, [(0xf001, 80)], []⟩ }
private def responsePlan : Plan :=
  let k : RouteKey := ⟨.response, 1, none, .explicitNone⟩
  ⟨k, [⟨"srv", rawFields rpcMethodUri, k, .unconfigured⟩], .unconfigured⟩
private def responseIDs : Numbers :=
  match bindSource responsePlan (rawFields rpcMethodUri) with
  | .bound ns => ns
  | _ => ⟨0, []⟩
private def requestKey : RouteKey := ⟨.request, 1, some (rawFields rpcMethodUri), .explicitNone⟩
private def callerID := (deriveID requestKey (rawFields rpcCallerUri)).getD 0
private def requestBytes : UPProtocol.Wires.Bytes :=
  let sender : E2E.Sender := ⟨.ofNat 32 callerID, 10, 11, 1, false⟩
  (Serialized.sendProtected (rpcCodec .request) sender [1] true).2.toOption.getD []
private def requestTag : RequestTag := ⟨callerID, stamp requestBytes⟩
private def rpcBinding : Binding :=
  { protection := some ⟨rpcMethodUri, "client", responsePlan, responseIDs, requestTag,
      .serialized (rpcCodec .response)⟩ }
private def sysA14_1 := runProfile [
  (ClockSample.both 100, .invoke false protInv none rpcBinding),
  (ClockSample.both 100, .act false 0 (.submit .ok))
]
private def sTimeoutAfterAbandon :=
  stepProfile sysA14_1 (ClockSample.both 111) (.act false 0 (.abandon { ready := [.request] }))
#guard (sTimeoutAfterAbandon.slots false).bind ProfileSlot.logicalClosedAt = some 110
end UPProtocol.Profile.Examples.CIHeldP016

/-! #### P017 pins `Profile.Execution.Rpc.ServerRequest` d=0. Clusters: HOLD-R2-PRO-11. Source
`UPProtocol/Examples/Profile.lean:831` (verbatim). -/
namespace UPProtocol.Profile.Examples.CIHeldP017
open UPProtocol.Transport
open UPProtocol.Profile.Transport.Metadata
open UPProtocol.Profile.Transport.Routes
open UPProtocol.Profile.Transport.Owned
open UPProtocol.Profile.Transport.ZeroCopy
open UPProtocol.Profile.Transport.LoLa
open UPProtocol.Profile.Transport.Iceoryx2
open UPProtocol.Profile.Transport.ReturnBank
open UPProtocol.Wires
open UPProtocol.Wires.E2E
open UPProtocol.Profile.Wires.Identity
open UPProtocol.Profile.Wires.Sender
open UPProtocol.Profile.Wires.Rpc
open UPProtocol.Profile.Wires.Serialized
open UPProtocol.Profile.Wires.Native
open UPProtocol.Execution
open UPProtocol.Execution.Rpc
open UPProtocol.Profile.Execution.Rpc
private def rpcMethodUri : UPProtocol.Execution.Uri :=
  { host := "srv", service := 1, instanceId := 1, major := 1, resource := 1 }
private def rpcCallerUri : UPProtocol.Execution.Uri :=
  { host := "cli", service := 2, instanceId := 1, major := 1, resource := 0 }
private def rpcCodec (k : Kind) : Serialized.Composition UPProtocol.Wires.Bytes :=
  let dep : UPProtocol.Wires.Rpc.Deployment := ⟨none, [(0xf001, ⟨0xf002, 2, 1, none, none⟩)]⟩
  { inner := Serialized.bytesContract ⟨.raw, 0xf002, 1, false, false⟩, deployment := dep,
    outer := 0xf001, kind := k, maxExtent := 80, routeBound := 80,
    policy := ⟨dep, [(0xf001, 80)], []⟩ }
private def responsePlan : Plan :=
  let k : RouteKey := ⟨.response, 1, none, .explicitNone⟩
  ⟨k, [⟨"srv", rawFields rpcMethodUri, k, .unconfigured⟩], .unconfigured⟩
private def requestKey : RouteKey := ⟨.request, 1, some (rawFields rpcMethodUri), .explicitNone⟩
private def callerID := (deriveID requestKey (rawFields rpcCallerUri)).getD 0
private def requestBytes : UPProtocol.Wires.Bytes :=
  let sender : E2E.Sender := ⟨.ofNat 32 callerID, 10, 11, 1, false⟩
  (Serialized.sendProtected (rpcCodec .request) sender [1] true).2.toOption.getD []
private def serverReceiver : Option UPProtocol.Profile.Execution.Rpc.Receiver := do
  let role : SendingRole := ⟨"srv", responsePlan.key, rawFields rpcMethodUri, .unconfigured⟩
  let responder ← (openBoundResponder role none).toOption
  let caller : Relation := ⟨"cli", rawFields rpcCallerUri, requestKey, .unconfigured⟩
  let table ← (rustTable ⟨requestKey, [caller], .unconfigured⟩ (fun _ => .counter)
    ⟨.asil, .e2e, .locked⟩ (fun _ => ⟨2, by decide, by decide⟩)).toOption
  return ⟨responder, table, .serialized (rpcCodec .request)⟩
private def expSrvReq : ServerRequest :=
  { id := 0, method := rpcMethodUri, source := rpcCallerUri, createdAt := 100, ttl := 10,
    protection := serverReceiver.map (·.snapshot ⟨callerID, [callerID]⟩),
    payload := some (.serialized (rpcCodec .request).outer requestBytes true) }
private def serverAt (wall : Nat) :=
  let m := stepProfile { receiver := serverReceiver } (.both 100) (.register rpcMethodUri .record)
  stepProfile m (.both wall) (.serverAdmit expSrvReq true)
private def srvTrace := serverAt 120
#guard srvTrace.dispatched = []
end UPProtocol.Profile.Examples.CIHeldP017

/-! #### P018 pins `Profile.Execution.Rpc.ServerRequest` d=0. Clusters: HOLD-R2-PRO-11. Source
`UPProtocol/Examples/Profile.lean:902` (verbatim). -/
namespace UPProtocol.Profile.Examples.CIHeldP018
open UPProtocol.Transport
open UPProtocol.Profile.Transport.Metadata
open UPProtocol.Profile.Transport.Routes
open UPProtocol.Profile.Transport.Owned
open UPProtocol.Profile.Transport.ZeroCopy
open UPProtocol.Profile.Transport.LoLa
open UPProtocol.Profile.Transport.Iceoryx2
open UPProtocol.Profile.Transport.ReturnBank
open UPProtocol.Wires
open UPProtocol.Wires.E2E
open UPProtocol.Profile.Wires.Identity
open UPProtocol.Profile.Wires.Sender
open UPProtocol.Profile.Wires.Rpc
open UPProtocol.Profile.Wires.Serialized
open UPProtocol.Profile.Wires.Native
open UPProtocol.Execution
open UPProtocol.Execution.Rpc
open UPProtocol.Profile.Execution.Rpc
private def rpcMethodUri : UPProtocol.Execution.Uri :=
  { host := "srv", service := 1, instanceId := 1, major := 1, resource := 1 }
private def rpcCallerUri : UPProtocol.Execution.Uri :=
  { host := "cli", service := 2, instanceId := 1, major := 1, resource := 0 }
private def rpcCodec (k : Kind) : Serialized.Composition UPProtocol.Wires.Bytes :=
  let dep : UPProtocol.Wires.Rpc.Deployment := ⟨none, [(0xf001, ⟨0xf002, 2, 1, none, none⟩)]⟩
  { inner := Serialized.bytesContract ⟨.raw, 0xf002, 1, false, false⟩, deployment := dep,
    outer := 0xf001, kind := k, maxExtent := 80, routeBound := 80,
    policy := ⟨dep, [(0xf001, 80)], []⟩ }
private def responsePlan : Plan :=
  let k : RouteKey := ⟨.response, 1, none, .explicitNone⟩
  ⟨k, [⟨"srv", rawFields rpcMethodUri, k, .unconfigured⟩], .unconfigured⟩
private def requestKey : RouteKey := ⟨.request, 1, some (rawFields rpcMethodUri), .explicitNone⟩
private def callerID := (deriveID requestKey (rawFields rpcCallerUri)).getD 0
private def requestBytes : UPProtocol.Wires.Bytes :=
  let sender : E2E.Sender := ⟨.ofNat 32 callerID, 10, 11, 1, false⟩
  (Serialized.sendProtected (rpcCodec .request) sender [1] true).2.toOption.getD []
private def serverReceiver : Option UPProtocol.Profile.Execution.Rpc.Receiver := do
  let role : SendingRole := ⟨"srv", responsePlan.key, rawFields rpcMethodUri, .unconfigured⟩
  let responder ← (openBoundResponder role none).toOption
  let caller : Relation := ⟨"cli", rawFields rpcCallerUri, requestKey, .unconfigured⟩
  let table ← (rustTable ⟨requestKey, [caller], .unconfigured⟩ (fun _ => .counter)
    ⟨.asil, .e2e, .locked⟩ (fun _ => ⟨2, by decide, by decide⟩)).toOption
  return ⟨responder, table, .serialized (rpcCodec .request)⟩
private def expSrvReq : ServerRequest :=
  { id := 0, method := rpcMethodUri, source := rpcCallerUri, createdAt := 100, ttl := 10,
    protection := serverReceiver.map (·.snapshot ⟨callerID, [callerID]⟩),
    payload := some (.serialized (rpcCodec .request).outer requestBytes true) }
private def protectedServerSys :=
  stepProfile { receiver := serverReceiver } (.both 100) (.register rpcMethodUri .record)
#guard (stepProfile protectedServerSys (.both 105) (.serverAdmit expSrvReq true)).dispatched == [0]
end UPProtocol.Profile.Examples.CIHeldP018

/-! #### P019 pins `Profile.Execution.Rpc.ServerAdmitVerdict.localCode` d=2;
`Profile.Execution.Rpc.serverAdmit` d=0. Clusters: HOLD-R2-PRO-11, HOLD-R2-PRO-17. Source
`UPProtocol/Examples/Profile.lean:1010` (verbatim). -/
namespace UPProtocol.Profile.Examples.CIHeldP019
open UPProtocol.Transport
open UPProtocol.Profile.Transport.Metadata
open UPProtocol.Profile.Transport.Routes
open UPProtocol.Profile.Transport.Owned
open UPProtocol.Profile.Transport.ZeroCopy
open UPProtocol.Profile.Transport.LoLa
open UPProtocol.Profile.Transport.Iceoryx2
open UPProtocol.Profile.Transport.ReturnBank
open UPProtocol.Wires
open UPProtocol.Wires.E2E
open UPProtocol.Profile.Wires.Identity
open UPProtocol.Profile.Wires.Sender
open UPProtocol.Profile.Wires.Rpc
open UPProtocol.Profile.Wires.Serialized
open UPProtocol.Profile.Wires.Native
open UPProtocol.Execution
open UPProtocol.Execution.Rpc
open UPProtocol.Profile.Execution.Rpc
private def baseId : UPProtocol.Transport.Id := ⟨0x01930000000071E6, 0x9342EF17E6C3D410⟩
private def readEvidence (r : Route) (m : Message) : ReadEvidence :=
  { decoded := some { attributes := { m with payload := none }, present := some m.payload.isSome,
                      format := r.metadataFormat, wire := some r.wire, family := some r.family,
                      layout := some r.metadataLayout } }
private def rpcMethodUri : UPProtocol.Execution.Uri :=
  { host := "srv", service := 1, instanceId := 1, major := 1, resource := 1 }
private def rpcCallerUri : UPProtocol.Execution.Uri :=
  { host := "cli", service := 2, instanceId := 1, major := 1, resource := 0 }
private def rpcCodec (k : Kind) : Serialized.Composition UPProtocol.Wires.Bytes :=
  let dep : UPProtocol.Wires.Rpc.Deployment := ⟨none, [(0xf001, ⟨0xf002, 2, 1, none, none⟩)]⟩
  { inner := Serialized.bytesContract ⟨.raw, 0xf002, 1, false, false⟩, deployment := dep,
    outer := 0xf001, kind := k, maxExtent := 80, routeBound := 80,
    policy := ⟨dep, [(0xf001, 80)], []⟩ }
private def responsePlan : Plan :=
  let k : RouteKey := ⟨.response, 1, none, .explicitNone⟩
  ⟨k, [⟨"srv", rawFields rpcMethodUri, k, .unconfigured⟩], .unconfigured⟩
private def requestKey : RouteKey := ⟨.request, 1, some (rawFields rpcMethodUri), .explicitNone⟩
private def callerID := (deriveID requestKey (rawFields rpcCallerUri)).getD 0
private def requestBytes : UPProtocol.Wires.Bytes :=
  let sender : E2E.Sender := ⟨.ofNat 32 callerID, 10, 11, 1, false⟩
  (Serialized.sendProtected (rpcCodec .request) sender [1] true).2.toOption.getD []
private def serverReceiver : Option UPProtocol.Profile.Execution.Rpc.Receiver := do
  let role : SendingRole := ⟨"srv", responsePlan.key, rawFields rpcMethodUri, .unconfigured⟩
  let responder ← (openBoundResponder role none).toOption
  let caller : Relation := ⟨"cli", rawFields rpcCallerUri, requestKey, .unconfigured⟩
  let table ← (rustTable ⟨requestKey, [caller], .unconfigured⟩ (fun _ => .counter)
    ⟨.asil, .e2e, .locked⟩ (fun _ => ⟨2, by decide, by decide⟩)).toOption
  return ⟨responder, table, .serialized (rpcCodec .request)⟩
private def plainServerSys := stepProfile {} (.both 100) (.register rpcMethodUri .record)
private def protectedServerSys :=
  stepProfile { receiver := serverReceiver } (.both 100) (.register rpcMethodUri .record)
private def cliUri : UPProtocol.Transport.Uri := ⟨"cli", 2, 1, 1, 0⟩
private def srvUri : UPProtocol.Transport.Uri := ⟨"srv", 1, 1, 1, 1⟩
private def reqId : UPProtocol.Transport.Id := ⟨UInt64.ofNat (100 * 65536 + 0x7000), baseId.low⟩
private def reqFrame (e2e : Bool) (ttl : Option Nat) : Message :=
  { id := reqId, kind := .request, source := cliUri, sink := some srvUri, priority := .cs4,
    ttl := ttl, encoding := some (if e2e then (rpcCodec .request).outer else 1),
    payload := some (if e2e then requestBytes.map UInt8.ofBitVec else [1]) }
private def reqRoute (e2e : Bool) (src : UPProtocol.Transport.Uri) : Route :=
  { number := 12, source := src, sink := some srvUri, storage := .owned,
    wire := .serialized, encoding := if e2e then (rpcCodec .request).outer else 1,
    maxBytes := 64, alignment := 8, zeroLength := true }
private def reqCap : Capability :=
  { storage := .owned, maxBytes := 64, alignment := 16, zeroLength := true,
    backingBytes := 1024 }
private def plainRecvSys : ProfileSystem := { plainServerSys with plain := .serialized 1 }
private def execUri (u : UPProtocol.Transport.Uri) : UPProtocol.Execution.Uri :=
  ⟨u.authority, .ofNat u.service, .ofNat u.instanceId, .ofNat u.major, .ofNat u.resource⟩
private def serverProjection (e2e : Bool) (frame : Message) : Option ServerRequest :=
  match frame.sink, frame.encoding with
  | some sink, some encoding =>
    some
      { id := frame.id.high.toNat * 2^64 + frame.id.low.toNat
        method := execUri sink
        source := execUri frame.source
        createdAt := frame.id.unix
        ttl := frame.ttl.getD 0
        priority := frame.priority
        protection :=
          if e2e then serverReceiver.map (·.snapshot ⟨callerID, [callerID]⟩) else none
        plain := .serialized 1
        payload := frame.payload.map fun bs => .serialized encoding (bs.map UInt8.toBitVec) true }
  | _, _ => none
private def receiveRequest (e2e : Bool) (routeSrc : UPProtocol.Transport.Uri)
    (frame : Message) (admitted : Bool) (m : ProfileSystem) :
    (ReadEvent × Bool × Nat) × ProfileSystem :=
  match admitProfileSpec .rpcRequest .receive (reqRoute e2e routeSrc) reqCap (.wire .serialized)
    none none e2e with
  | none => ((.routeRejected, false, 0), m)
  | some ph =>
    let ev := { readEvidence ph.core.route frame with
      admittedSender := if admitted then some frame.source else none
      wallNow := m.wallNow }
    let metaOk := ev.decoded.any fun d =>
      (checkTypedMetadata ph.core.route d frame.bytes.length).isOk
    let (obs, calls) := (readFrameObservedM (μ := StateM Nat) ph frame true
      (fun bs => do modify (· + 1); pure (.ok bs)) ev).run 0
    match obs.event, serverProjection e2e frame with
    | .zeroTtl, some req | .accepted, some req =>
      ((obs.event, metaOk, calls), (serverAdmit m req).2)
    | e, _ => ((e, metaOk, calls), m)
private def stateOf (m : ProfileSystem) : Option Replay.State :=
  m.receiver.map fun (rx : UPProtocol.Profile.Execution.Rpc.Receiver) =>
    (rx.snapshot ⟨callerID, [callerID]⟩).state
private def receiveCase (e2e : Bool) (src : UPProtocol.Transport.Uri) (frame : Message)
    (admitted : Bool) :=
  let base := if e2e then protectedServerSys else plainRecvSys
  let ((e, metaOk, calls), t) := receiveRequest e2e src frame admitted base
  (e, metaOk, calls, t.ingress.serverZeroTtl, t.ingress.totalServerRefusals,
    t.serverAnswers.map (fun (a : ServerAnswer) => a.response.code), t.dispatched,
    t.returns.charged.length,
    stateOf t == stateOf base)
#guard [false, true].all fun e2e =>
  receiveCase e2e { cliUri with authority := "x" } (reqFrame e2e (some 0)) true ==
    (.metadata .filter, false, 0, 0, 0, [], [], 0, true)
end UPProtocol.Profile.Examples.CIHeldP019

/-! #### P020 pins `Profile.Execution.Rpc.ServerAdmitVerdict.localCode` d=2;
`Profile.Execution.Rpc.serverAdmit` d=0. Clusters: HOLD-R2-PRO-11, HOLD-R2-PRO-17. Source
`UPProtocol/Examples/Profile.lean:1013` (verbatim). -/
namespace UPProtocol.Profile.Examples.CIHeldP020
open UPProtocol.Transport
open UPProtocol.Profile.Transport.Metadata
open UPProtocol.Profile.Transport.Routes
open UPProtocol.Profile.Transport.Owned
open UPProtocol.Profile.Transport.ZeroCopy
open UPProtocol.Profile.Transport.LoLa
open UPProtocol.Profile.Transport.Iceoryx2
open UPProtocol.Profile.Transport.ReturnBank
open UPProtocol.Wires
open UPProtocol.Wires.E2E
open UPProtocol.Profile.Wires.Identity
open UPProtocol.Profile.Wires.Sender
open UPProtocol.Profile.Wires.Rpc
open UPProtocol.Profile.Wires.Serialized
open UPProtocol.Profile.Wires.Native
open UPProtocol.Execution
open UPProtocol.Execution.Rpc
open UPProtocol.Profile.Execution.Rpc
private def baseId : UPProtocol.Transport.Id := ⟨0x01930000000071E6, 0x9342EF17E6C3D410⟩
private def readEvidence (r : Route) (m : Message) : ReadEvidence :=
  { decoded := some { attributes := { m with payload := none }, present := some m.payload.isSome,
                      format := r.metadataFormat, wire := some r.wire, family := some r.family,
                      layout := some r.metadataLayout } }
private def rpcMethodUri : UPProtocol.Execution.Uri :=
  { host := "srv", service := 1, instanceId := 1, major := 1, resource := 1 }
private def rpcCallerUri : UPProtocol.Execution.Uri :=
  { host := "cli", service := 2, instanceId := 1, major := 1, resource := 0 }
private def rpcCodec (k : Kind) : Serialized.Composition UPProtocol.Wires.Bytes :=
  let dep : UPProtocol.Wires.Rpc.Deployment := ⟨none, [(0xf001, ⟨0xf002, 2, 1, none, none⟩)]⟩
  { inner := Serialized.bytesContract ⟨.raw, 0xf002, 1, false, false⟩, deployment := dep,
    outer := 0xf001, kind := k, maxExtent := 80, routeBound := 80,
    policy := ⟨dep, [(0xf001, 80)], []⟩ }
private def responsePlan : Plan :=
  let k : RouteKey := ⟨.response, 1, none, .explicitNone⟩
  ⟨k, [⟨"srv", rawFields rpcMethodUri, k, .unconfigured⟩], .unconfigured⟩
private def requestKey : RouteKey := ⟨.request, 1, some (rawFields rpcMethodUri), .explicitNone⟩
private def callerID := (deriveID requestKey (rawFields rpcCallerUri)).getD 0
private def requestBytes : UPProtocol.Wires.Bytes :=
  let sender : E2E.Sender := ⟨.ofNat 32 callerID, 10, 11, 1, false⟩
  (Serialized.sendProtected (rpcCodec .request) sender [1] true).2.toOption.getD []
private def serverReceiver : Option UPProtocol.Profile.Execution.Rpc.Receiver := do
  let role : SendingRole := ⟨"srv", responsePlan.key, rawFields rpcMethodUri, .unconfigured⟩
  let responder ← (openBoundResponder role none).toOption
  let caller : Relation := ⟨"cli", rawFields rpcCallerUri, requestKey, .unconfigured⟩
  let table ← (rustTable ⟨requestKey, [caller], .unconfigured⟩ (fun _ => .counter)
    ⟨.asil, .e2e, .locked⟩ (fun _ => ⟨2, by decide, by decide⟩)).toOption
  return ⟨responder, table, .serialized (rpcCodec .request)⟩
private def plainServerSys := stepProfile {} (.both 100) (.register rpcMethodUri .record)
private def protectedServerSys :=
  stepProfile { receiver := serverReceiver } (.both 100) (.register rpcMethodUri .record)
private def cliUri : UPProtocol.Transport.Uri := ⟨"cli", 2, 1, 1, 0⟩
private def srvUri : UPProtocol.Transport.Uri := ⟨"srv", 1, 1, 1, 1⟩
private def reqId : UPProtocol.Transport.Id := ⟨UInt64.ofNat (100 * 65536 + 0x7000), baseId.low⟩
private def reqFrame (e2e : Bool) (ttl : Option Nat) : Message :=
  { id := reqId, kind := .request, source := cliUri, sink := some srvUri, priority := .cs4,
    ttl := ttl, encoding := some (if e2e then (rpcCodec .request).outer else 1),
    payload := some (if e2e then requestBytes.map UInt8.ofBitVec else [1]) }
private def reqRoute (e2e : Bool) (src : UPProtocol.Transport.Uri) : Route :=
  { number := 12, source := src, sink := some srvUri, storage := .owned,
    wire := .serialized, encoding := if e2e then (rpcCodec .request).outer else 1,
    maxBytes := 64, alignment := 8, zeroLength := true }
private def reqCap : Capability :=
  { storage := .owned, maxBytes := 64, alignment := 16, zeroLength := true,
    backingBytes := 1024 }
private def plainRecvSys : ProfileSystem := { plainServerSys with plain := .serialized 1 }
private def execUri (u : UPProtocol.Transport.Uri) : UPProtocol.Execution.Uri :=
  ⟨u.authority, .ofNat u.service, .ofNat u.instanceId, .ofNat u.major, .ofNat u.resource⟩
private def serverProjection (e2e : Bool) (frame : Message) : Option ServerRequest :=
  match frame.sink, frame.encoding with
  | some sink, some encoding =>
    some
      { id := frame.id.high.toNat * 2^64 + frame.id.low.toNat
        method := execUri sink
        source := execUri frame.source
        createdAt := frame.id.unix
        ttl := frame.ttl.getD 0
        priority := frame.priority
        protection :=
          if e2e then serverReceiver.map (·.snapshot ⟨callerID, [callerID]⟩) else none
        plain := .serialized 1
        payload := frame.payload.map fun bs => .serialized encoding (bs.map UInt8.toBitVec) true }
  | _, _ => none
private def receiveRequest (e2e : Bool) (routeSrc : UPProtocol.Transport.Uri)
    (frame : Message) (admitted : Bool) (m : ProfileSystem) :
    (ReadEvent × Bool × Nat) × ProfileSystem :=
  match admitProfileSpec .rpcRequest .receive (reqRoute e2e routeSrc) reqCap (.wire .serialized)
    none none e2e with
  | none => ((.routeRejected, false, 0), m)
  | some ph =>
    let ev := { readEvidence ph.core.route frame with
      admittedSender := if admitted then some frame.source else none
      wallNow := m.wallNow }
    let metaOk := ev.decoded.any fun d =>
      (checkTypedMetadata ph.core.route d frame.bytes.length).isOk
    let (obs, calls) := (readFrameObservedM (μ := StateM Nat) ph frame true
      (fun bs => do modify (· + 1); pure (.ok bs)) ev).run 0
    match obs.event, serverProjection e2e frame with
    | .zeroTtl, some req | .accepted, some req =>
      ((obs.event, metaOk, calls), (serverAdmit m req).2)
    | e, _ => ((e, metaOk, calls), m)
private def stateOf (m : ProfileSystem) : Option Replay.State :=
  m.receiver.map fun (rx : UPProtocol.Profile.Execution.Rpc.Receiver) =>
    (rx.snapshot ⟨callerID, [callerID]⟩).state
private def receiveCase (e2e : Bool) (src : UPProtocol.Transport.Uri) (frame : Message)
    (admitted : Bool) :=
  let base := if e2e then protectedServerSys else plainRecvSys
  let ((e, metaOk, calls), t) := receiveRequest e2e src frame admitted base
  (e, metaOk, calls, t.ingress.serverZeroTtl, t.ingress.totalServerRefusals,
    t.serverAnswers.map (fun (a : ServerAnswer) => a.response.code), t.dispatched,
    t.returns.charged.length,
    stateOf t == stateOf base)
#guard receiveCase true { cliUri with authority := "" }
    { reqFrame true (some 0) with source.authority := "" } false ==
  (.undeclaredSender, true, 0, 0, 0, [], [], 0, true)
end UPProtocol.Profile.Examples.CIHeldP020

/-! #### P021 pins `Profile.Transport.ReturnBank.routeBudgetOk` d=1. Clusters: (governed only).
Source `UPProtocol/Examples/Profile.lean:1701` (verbatim). -/
namespace UPProtocol.Profile.Examples.CIHeldP021
open UPProtocol.Transport
open UPProtocol.Profile.Transport.Metadata
open UPProtocol.Profile.Transport.Routes
open UPProtocol.Profile.Transport.Owned
open UPProtocol.Profile.Transport.ZeroCopy
open UPProtocol.Profile.Transport.LoLa
open UPProtocol.Profile.Transport.Iceoryx2
open UPProtocol.Profile.Transport.ReturnBank
open UPProtocol.Wires
open UPProtocol.Wires.E2E
open UPProtocol.Profile.Wires.Identity
open UPProtocol.Profile.Wires.Sender
open UPProtocol.Profile.Wires.Rpc
open UPProtocol.Profile.Wires.Serialized
open UPProtocol.Profile.Wires.Native
open UPProtocol.Execution
open UPProtocol.Execution.Rpc
open UPProtocol.Profile.Execution.Rpc
private def srcUri : UPProtocol.Transport.Uri := ⟨"device1", 0x3BA, 1, 3, 0x9876⟩
private def baseId : UPProtocol.Transport.Id := ⟨0x01930000000071E6, 0x9342EF17E6C3D410⟩
private def emptyMsg : UPProtocol.Transport.Message :=
  { id := baseId, source := srcUri, kind := .publish, encoding := none, payload := none }
private def t1bPullRoute : Route :=
  { number := 7, source := srcUri, storage := .zeroCopy,
    maxBytes := 2, depth := 2, slots := 3, alignment := 1 }
private def t1bPullLimits : UPProtocol.Transport.Iceoryx2.Limits :=
  { metadata := 1, payload := 2, alignment := 1,
    addressMax := 2^64 - 1, objectMax := 2^63 - 1, alignmentMax := 2^63 }
private def t1bRefusedFrm : UPProtocol.Transport.Iceoryx2.Frame :=
  ⟨8, UPProtocol.Transport.Iceoryx2.header .littleEndian ⟨0, 0, 0, 1⟩, 64, [0]⟩
private def t1bAdmittedFrm : UPProtocol.Transport.Iceoryx2.Frame :=
  ⟨8, UPProtocol.Transport.Iceoryx2.header .littleEndian ⟨1, 1, 1, 1⟩, 64, [1, 8]⟩
private def t1bPullDecode : UPProtocol.Transport.Bytes → Option Decoded := fun bs =>
  if bs == [1] then
    some { attributes := { emptyMsg with encoding := some 0 }, present := some true }
  else none
private def t1bReceiver (h active work : Nat) (budgets : List (Nat × Nat)) :
    Option PullReceiver := do
  let entries ← budgets.mapM fun (route, _) => do
    let ph ← admitProfileRoute .receive { t1bPullRoute with number := route }
      { storage := .zeroCopy }
    let ch ← (BoundChannel.bind ph t1bPullLimits t1bPullDecode).toOption
    return (⟨ch, work⟩ : PullBinding)
  let ep : EndpointProvision :=
    { activeEndpoints := active, extraEndpoints := 2 * h, routeBudgets := budgets,
      aggregateH := h, bounds := ⟨2, 3, 3⟩, subStorage := 100, retStorage := 100 }
  (provisionPull ep entries).toOption
private def arrive (endpoint : Nat) : UPProtocol.Profile.Transport.ReturnBank.Event :=
  { actor := .transport, action := .arrive, route := some 7, endpoint := ⟨endpoint, 0⟩ }
private def t1bPullBank (h work : Nat) : Option PullReceiver := do
  let rx ← t1bReceiver h 1 work [(7, h)]
  return (rx.step (arrive 0)).step (arrive 0)
private def t1bFetch (id : Nat) := if id < 1 then t1bRefusedFrm else t1bAdmittedFrm
#guard (t1bPullBank 1 3).any fun rx =>
  let (out, after) := pullCall rx 7 t1bFetch
  let t := pullTrace rx 7 t1bFetch
  match out with
  | .error .resourceExhausted =>
    t.stop == .hExhausted && t.examined == 1 && valid after.bank &&
      used after.bank == 1 && after.bank.refusals == [(0, 7, .binding .extent)] &&
      (after.bank.endpoints[0]?.map Endpoint.incoming) == some [(1, some 7)]
  | _ => false
end UPProtocol.Profile.Examples.CIHeldP021

/-! #### P022 pins `Safety.coverageGap` d=0. Clusters: HOLD-RT2-Q278, HOLD-RT2-Q279. Source
`UPProtocol/Examples/Safety.lean:539` (verbatim). -/
namespace UPProtocol.Safety.Examples.CIHeldP022
private def timing : Timing :=
  { clock := ⟨1, 65535⟩, binding := .pull true, deadline := 1024, latency := 24,
    resolution := 2, publication := some 10 }
private def budget : Budget :=
  { period := 980, jitter := 20, readDelay := 20, reaction := 30,
    routeLimit := 1134, ftti := 1134 }
private def qos : QoS :=
  { depth := 1, priority := .cs4, reliable := true, dropOldest := false, timing := some timing }
private def parts : List Source := [.package 7 2, .part 8 3]
private def route : Route :=
  { routeId := 12, key := 19, requested := qos, offered := qos, finite := some (.response 182),
    responseBound := some 182, assurance := some .asilB, assessed := some .asilB,
    budget := some budget.routeLimit, sources := parts, fact := none, contexts := [6],
    timingSupport := { phases := .given [1], reset := .given (.scope 3),
                       faults := .given [5, 7], configuration := .given (.package 7 2),
                       record := .given (.part 8 3, .established) },
    endingSources := ⟨some (some (.declared 1)), none⟩, endingContext := some (1, .eligible),
    assuranceSupport := { configuration := .given (.package 7 2),
                          record := .given (.package 7 2, .established) } }
private def setup : Setup :=
  { mode := .locked, routes := [route],
    evidence := { declared := parts, graph := some parts, members := some parts, asil := true,
                  level := some .b,
                  certificates := [⟨12, .timing (.response 182), route.timingSupport, [6]⟩,
                    ⟨12, .timing (.detection 1084), route.timingSupport, [6]⟩,
                    ⟨12, .assurance .asilB, route.assuranceSupport, [6]⟩],
                  packages := [{ id := 7, revision := 2, authority := some .supported }],
                  compatibility := [.package 7 2],
                  compatRecords := [{ package := .package 7 2, releaser := .supported,
                                      components := [.part 8 3], contexts := [6] }] },
    capacity := 4096, provider := 4, contract := .package 7 2,
    reachability := [⟨.route 12, .acquire, 77, [1], [1]⟩],
    operations := [⟨.package 7 2, .supported, .part 8 3, .route 12, .acquire, 77, 1⟩],
    utcNs := some 0, releaseDay := 0, check := ⟨4, .package 7 2, true⟩, placed := true }
private def path (op : Operation) (i : Nat) : Path :=
  { operation := op, worker := i, dispatch := i + 1, wake := i + 2,
    callback := i + 3, atomic := i + 4, waitsFor := none }
private def graph : Graph :=
  { edges := [(54, 75), (75, 76)], named := [76],
    paths := [path .traffic 10, path .arrival 20, path .deadline 30, path .health 40,
      path .send 100, path .drop 110, path .handoff 120, path .expiry 130,
      path .peerFailure 140, path .capacity 150,
      { path (.release .element) 50 with waitsFor := some 76 }, path (.release .binding) 60,
      { path (.release .element) 80 with index := 1 },
      { path (.release .binding) 90 with index := 1 }] }
private def acquireDecl : GuaranteeDecl :=
  { scope := .route 12, guarantee := .acquire, kind := some .routeScoped,
    required := true, message := some 77,
    state := .established, configuration := some (.package 7 2), evidence := some (.part 8 3),
    covered := some [1], closure := some [1], contexts := some [6], phases := some [1],
    domain := some .notApplicable, causes := some .notApplicable }
#guard coverageGap setup acquireDecl = none
end UPProtocol.Safety.Examples.CIHeldP022

/-! #### P023 pins `Safety.coverageGap` d=0. Clusters: HOLD-RT2-Q278, HOLD-RT2-Q279. Source
`UPProtocol/Examples/Safety.lean:540` (verbatim). -/
namespace UPProtocol.Safety.Examples.CIHeldP023
private def timing : Timing :=
  { clock := ⟨1, 65535⟩, binding := .pull true, deadline := 1024, latency := 24,
    resolution := 2, publication := some 10 }
private def budget : Budget :=
  { period := 980, jitter := 20, readDelay := 20, reaction := 30,
    routeLimit := 1134, ftti := 1134 }
private def qos : QoS :=
  { depth := 1, priority := .cs4, reliable := true, dropOldest := false, timing := some timing }
private def parts : List Source := [.package 7 2, .part 8 3]
private def route : Route :=
  { routeId := 12, key := 19, requested := qos, offered := qos, finite := some (.response 182),
    responseBound := some 182, assurance := some .asilB, assessed := some .asilB,
    budget := some budget.routeLimit, sources := parts, fact := none, contexts := [6],
    timingSupport := { phases := .given [1], reset := .given (.scope 3),
                       faults := .given [5, 7], configuration := .given (.package 7 2),
                       record := .given (.part 8 3, .established) },
    endingSources := ⟨some (some (.declared 1)), none⟩, endingContext := some (1, .eligible),
    assuranceSupport := { configuration := .given (.package 7 2),
                          record := .given (.package 7 2, .established) } }
private def setup : Setup :=
  { mode := .locked, routes := [route],
    evidence := { declared := parts, graph := some parts, members := some parts, asil := true,
                  level := some .b,
                  certificates := [⟨12, .timing (.response 182), route.timingSupport, [6]⟩,
                    ⟨12, .timing (.detection 1084), route.timingSupport, [6]⟩,
                    ⟨12, .assurance .asilB, route.assuranceSupport, [6]⟩],
                  packages := [{ id := 7, revision := 2, authority := some .supported }],
                  compatibility := [.package 7 2],
                  compatRecords := [{ package := .package 7 2, releaser := .supported,
                                      components := [.part 8 3], contexts := [6] }] },
    capacity := 4096, provider := 4, contract := .package 7 2,
    reachability := [⟨.route 12, .acquire, 77, [1], [1]⟩],
    operations := [⟨.package 7 2, .supported, .part 8 3, .route 12, .acquire, 77, 1⟩],
    utcNs := some 0, releaseDay := 0, check := ⟨4, .package 7 2, true⟩, placed := true }
private def path (op : Operation) (i : Nat) : Path :=
  { operation := op, worker := i, dispatch := i + 1, wake := i + 2,
    callback := i + 3, atomic := i + 4, waitsFor := none }
private def graph : Graph :=
  { edges := [(54, 75), (75, 76)], named := [76],
    paths := [path .traffic 10, path .arrival 20, path .deadline 30, path .health 40,
      path .send 100, path .drop 110, path .handoff 120, path .expiry 130,
      path .peerFailure 140, path .capacity 150,
      { path (.release .element) 50 with waitsFor := some 76 }, path (.release .binding) 60,
      { path (.release .element) 80 with index := 1 },
      { path (.release .binding) 90 with index := 1 }] }
private def acquireDecl : GuaranteeDecl :=
  { scope := .route 12, guarantee := .acquire, kind := some .routeScoped,
    required := true, message := some 77,
    state := .established, configuration := some (.package 7 2), evidence := some (.part 8 3),
    covered := some [1], closure := some [1], contexts := some [6], phases := some [1],
    domain := some .notApplicable, causes := some .notApplicable }
#guard coverageGap { setup with operations := [] } acquireDecl = some (.operation 1)
end UPProtocol.Safety.Examples.CIHeldP023

/-! #### P024 pins `Transport.SomeIp.judge` d=1. Clusters: HOLD-R2-TRN-08H. Source
`UPProtocol/Examples/Transport.lean:825` (verbatim). -/
namespace UPProtocol.Transport.Examples.WireTrace.CIHeldP024
open Classic
open SomeIp
private def config : Config :=
  { mapping := .cloudEvents, localName := some "local", limit := 1, claims := [(7,3)] }
private def service := (register { config } registration).2
private def stock : SomeIp.Wire :=
  { service := 3, resource := 7, client := 17, session := 1, major := 1, kind := 0 }
#guard (reserve method { capacity := 0 } (runtime 1000) stock .accepted).counts == [.capacity]
end UPProtocol.Transport.Examples.WireTrace.CIHeldP024

/-! #### P025 pins `Transport.SomeIp.applySdResult` d=2; `Transport.SomeIp.eventMessage` d=2;
`Transport.SomeIp.ingest` d=0; `Transport.SomeIp.receiveEvent` d=1. Clusters: HOLD-RT2-Q123.
Source `UPProtocol/Examples/Transport.lean:1045` (verbatim). -/
namespace UPProtocol.Transport.Examples.WireTrace.CIHeldP025
open Classic
open SomeIp
private def config : Config :=
  { mapping := .cloudEvents, localName := some "local", limit := 1, claims := [(7,3)] }
private def service := (register { config } registration).2
private def pushService : SomeIp.Service :=
  { classic := service, mechanism := .push, bound := 1 }
private def pullService := { pushService with mechanism := Mechanism.pull }
private def testKey : SdKey := ⟨⟨method.server,3,1,1,1⟩,1⟩
private def testStack : SdStack := ⟨fun _ => true, fun _ => some [.nack testKey]⟩
private def observeSd (bs : Bytes) (stack : SdStack) :=
  (ingest method pullService (runtime 1000) bs (sd := some stack)).cache.counts
#guard observeSd [255,255,129] testStack == [.framing]
end UPProtocol.Transport.Examples.WireTrace.CIHeldP025

/-! #### P026 pins `Transport.SomeIp.applySdResult` d=2; `Transport.SomeIp.eventMessage` d=2;
`Transport.SomeIp.ingest` d=0; `Transport.SomeIp.receiveEvent` d=1. Clusters: HOLD-RT2-Q123.
Source `UPProtocol/Examples/Transport.lean:1046` (verbatim). -/
namespace UPProtocol.Transport.Examples.WireTrace.CIHeldP026
open Classic
open SomeIp
private def config : Config :=
  { mapping := .cloudEvents, localName := some "local", limit := 1, claims := [(7,3)] }
private def service := (register { config } registration).2
private def pushService : SomeIp.Service :=
  { classic := service, mechanism := .push, bound := 1 }
private def pullService := { pushService with mechanism := Mechanism.pull }
private def testKey : SdKey := ⟨⟨method.server,3,1,1,1⟩,1⟩
private def testStack : SdStack := ⟨fun _ => true, fun _ => some [.nack testKey]⟩
private def observeSd (bs : Bytes) (stack : SdStack) :=
  (ingest method pullService (runtime 1000) bs (sd := some stack)).cache.counts
#guard observeSd [255,255,129,0] testStack == []
end UPProtocol.Transport.Examples.WireTrace.CIHeldP026

/-! #### P027 pins `Transport.SomeIp.sendEventCore` d=1. Clusters: HOLD-RT2-Q123, HOLD-SC-04. Source
`UPProtocol/Examples/Transport.lean:1058` (verbatim). -/
namespace UPProtocol.Transport.Examples.WireTrace.CIHeldP027
open Classic
open SomeIp
private def event : Contract :=
  { method with kind := .publish, address := publication.source }
private def unreachable := { runtime 1000 with offered := false }
#guard (sendEvent event {} unreachable publication []).toOption.isSome
end UPProtocol.Transport.Examples.WireTrace.CIHeldP027

/-! #### P028 pins `Transport.SomeIp.sendEventCore` d=1. Clusters: HOLD-RT2-Q123, HOLD-SC-04. Source
`UPProtocol/Examples/Transport.lean:1079` (verbatim). -/
namespace UPProtocol.Transport.Examples.WireTrace.CIHeldP028
open Classic
open SomeIp
private def event : Contract :=
  { method with kind := .publish, address := publication.source }
#guard ((sendEventCtx event {} (runtime 1000) publication []).toOption.map (·.2.1)) ==
  some .fanout
end UPProtocol.Transport.Examples.WireTrace.CIHeldP028

/-! #### P029 pins `Wires.Rpc.Described` d=0. Clusters: (governed only). Source
`UPProtocol/Examples/Wires.lean:1950` (verbatim). -/
namespace UPProtocol.Wires.Examples.SerializedCases.CIHeldP029
open E2E
open Native
open Serialized
private def countedDesc : Rpc.Described := ⟨0xf001,1,1,none,none⟩
private def singleton : Rpc.Deployment := ⟨none,[(0xf003,countedDesc)]⟩
#guard !xcdrIdentifierValid singleton [⟨0xf00a,3,2⟩] 0xf004 2
end UPProtocol.Wires.Examples.SerializedCases.CIHeldP029

/-! #### P030 pins `Wires.Rpc.Described` d=0. Clusters: (governed only). Source
`UPProtocol/Examples/Wires.lean:1953` (verbatim). -/
namespace UPProtocol.Wires.Examples.SerializedCases.CIHeldP030
open E2E
open Native
open Serialized
private def countedDesc : Rpc.Described := ⟨0xf001,1,1,none,none⟩
#guard [0,1,0xe000,0xffff,0x10000].all fun n =>
  !Rpc.Deployment.valid ⟨none,[(0xf003,{countedDesc with inner := n})]⟩
end UPProtocol.Wires.Examples.SerializedCases.CIHeldP030

/-! #### P031 pins `Execution.Discovery.Search.consumedDispatches` d=0. Clusters: HOLD-R2-EXE-09.
Source `UPProtocol/Thm/Execution/Discovery.lean:1745` (Wave 0A hand-written pin in that file
context). -/
namespace UPProtocol.Execution.Discovery.Controls.CIHeldP031
private def ha : Host := ⟨"a", by decide⟩
private def hb : Host := ⟨"b", by decide⟩
private def hc : Host := ⟨"c", by decide⟩
private def leaf : Site := { host := ha, parent := some hb }
private def domain : Site := { host := hb, parent := some hc }
private def parent : Site := { host := hb, parent := none }
private def a : Topic :=
  ⟨⟨"a", 1, 1, 1, 32768⟩, 32768, "A", "Event", ["front"], some 1, 0⟩
private def b : Topic :=
  { a with uri := { a.uri with resource := 32769 }, id := 32769, name := "B" }
private def denied : Topic := { a with permission := some 3 }
private def svc : Uri := { a.uri with resource := 0 }
private def method : Uri := { svc with resource := 1 }
private def wildcard : Uri := ⟨"*", 1, 65535, 255, 65535⟩
private def findQ : Query :=
  { site := leaf, policy := fun _ => .visible, method := .find, pattern := some wildcard
    recursive := true, permitted := true, level := 1, ttl := 500 }
private def topics : Query := { findQ with method := .topics }
private def own (x : Topic) (writer := 1) (seq := 0) : Entry :=
  fromParent 0 0 0 (.topic x) .localAuth seq writer none writer
private def d (child server : Host) (m : Method) (t ttl : Nat) : Dispatch :=
  ⟨child, server, m, some wildcard, t, ttl⟩
private def answer (site : Site) (rows : List Entry) (grant : Dispatch) (full : Bool) : Level :=
  ⟨site, rows, ⟨grant, full⟩, none⟩
private def middle (rows : List Entry) : Search :=
  visit (start topics 0 rows) 10 (.parent (answer domain [own denied 5] (d ha hb .topics 0 500)
    true))
-- Search.consumedDispatches: one accepted parent hop consumes exactly its dispatch.
#guard (middle []).consumedDispatches == [d ha hb .topics 0 500] &&
  (start topics 0 []).consumedDispatches.isEmpty
end UPProtocol.Execution.Discovery.Controls.CIHeldP031

/-! #### P032 pins `Execution.Discovery.allowed` d=0. Clusters: HOLD-POL-01. Source
`UPProtocol/Thm/Execution/Discovery.lean:1745` (Wave 0A hand-written pin in that file
context). -/
namespace UPProtocol.Execution.Discovery.Controls.CIHeldP032
private def ha : Host := ⟨"a", by decide⟩
private def hb : Host := ⟨"b", by decide⟩
private def leaf : Site := { host := ha, parent := some hb }
private def parent : Site := { host := hb, parent := none }
private def a : Topic :=
  ⟨⟨"a", 1, 1, 1, 32768⟩, 32768, "A", "Event", ["front"], some 1, 0⟩
private def b : Topic :=
  { a with uri := { a.uri with resource := 32769 }, id := 32769, name := "B" }
private def denied : Topic := { a with permission := some 3 }
private def svc : Uri := { a.uri with resource := 0 }
private def method : Uri := { svc with resource := 1 }
private def wildcard : Uri := ⟨"*", 1, 65535, 255, 65535⟩
private def findQ : Query :=
  { site := leaf, policy := fun _ => .visible, method := .find, pattern := some wildcard
    recursive := true, permitted := true, level := 1, ttl := 500 }
private def topics : Query := { findQ with method := .topics }
private def service (u : Uri) : Entry := fromParent 0 0 0 (.service u) .localAuth
-- HOLD-POL-01: `allowed` on the winning record. A visible service passes only when permitted;
-- a topic passes unless hidden or above the caller's level.
#guard allowed findQ (.service svc) && !allowed { findQ with permitted := false } (.service svc) &&
  allowed topics (.topic a) && !allowed topics (.topic denied) &&
  allowed { topics with level := 3 } (.topic denied) &&
  !allowed { topics with hidden := [a.uri] } (.topic a)
end UPProtocol.Execution.Discovery.Controls.CIHeldP032

/-! #### P033 pins `Execution.Discovery.issue` d=1. Clusters: HOLD-FQ-04. Source
`UPProtocol/Thm/Execution/Discovery.lean:1756` (verbatim). -/
namespace UPProtocol.Execution.Discovery.Controls.CIHeldP033
private def ha : Host := ⟨"a", by decide⟩
private def hb : Host := ⟨"b", by decide⟩
private def leaf : Site := { host := ha, parent := some hb }
private def parent : Site := { host := hb, parent := none }
private def a : Topic :=
  ⟨⟨"a", 1, 1, 1, 32768⟩, 32768, "A", "Event", ["front"], some 1, 0⟩
private def b : Topic :=
  { a with uri := { a.uri with resource := 32769 }, id := 32769, name := "B" }
private def svc : Uri := { a.uri with resource := 0 }
private def method : Uri := { svc with resource := 1 }
private def wildcard : Uri := ⟨"*", 1, 65535, 255, 65535⟩
private def findQ : Query :=
  { site := leaf, policy := fun _ => .visible, method := .find, pattern := some wildcard
    recursive := true, permitted := true, level := 1, ttl := 500 }
private def topics : Query := { findQ with method := .topics }
#guard (start topics 500 [] 0).result == some (.error .deadlineExceeded)
end UPProtocol.Execution.Discovery.Controls.CIHeldP033

/-! #### P034 pins `Execution.Discovery.issue` d=1; `Execution.Discovery.visitTimed` d=0. Clusters:
HOLD-FQ-04, HOLD-R2-EXE-09. Source `UPProtocol/Thm/Execution/Discovery.lean:1762`
(verbatim). -/
namespace UPProtocol.Execution.Discovery.Controls.CIHeldP034
private def ha : Host := ⟨"a", by decide⟩
private def hb : Host := ⟨"b", by decide⟩
private def leaf : Site := { host := ha, parent := some hb }
private def parent : Site := { host := hb, parent := none }
private def a : Topic :=
  ⟨⟨"a", 1, 1, 1, 32768⟩, 32768, "A", "Event", ["front"], some 1, 0⟩
private def b : Topic :=
  { a with uri := { a.uri with resource := 32769 }, id := 32769, name := "B" }
private def svc : Uri := { a.uri with resource := 0 }
private def method : Uri := { svc with resource := 1 }
private def wildcard : Uri := ⟨"*", 1, 65535, 255, 65535⟩
private def findQ : Query :=
  { site := leaf, policy := fun _ => .visible, method := .find, pattern := some wildcard
    recursive := true, permitted := true, level := 1, ttl := 500 }
private def topics : Query := { findQ with method := .topics }
#guard (visitTimed (start topics 0 []) (some 500) (.finish)).result == none
end UPProtocol.Execution.Discovery.Controls.CIHeldP034

/-! #### P035 pins `Execution.Discovery.visitTimed` d=0. Clusters: HOLD-R2-EXE-09. Source
`UPProtocol/Thm/Execution/Discovery.lean:1763` (verbatim). -/
namespace UPProtocol.Execution.Discovery.Controls.CIHeldP035
private def ha : Host := ⟨"a", by decide⟩
private def hb : Host := ⟨"b", by decide⟩
private def leaf : Site := { host := ha, parent := some hb }
private def parent : Site := { host := hb, parent := none }
private def a : Topic :=
  ⟨⟨"a", 1, 1, 1, 32768⟩, 32768, "A", "Event", ["front"], some 1, 0⟩
private def b : Topic :=
  { a with uri := { a.uri with resource := 32769 }, id := 32769, name := "B" }
private def svc : Uri := { a.uri with resource := 0 }
private def method : Uri := { svc with resource := 1 }
private def wildcard : Uri := ⟨"*", 1, 65535, 255, 65535⟩
private def findQ : Query :=
  { site := leaf, policy := fun _ => .visible, method := .find, pattern := some wildcard
    recursive := true, permitted := true, level := 1, ttl := 500 }
private def topics : Query := { findQ with method := .topics }
#guard (visitTimed (start topics 0 []) none (.finish)).result == some (.error .deadlineExceeded)
end UPProtocol.Execution.Discovery.Controls.CIHeldP035

/-! #### P036 pins `Execution.Discovery.returning` d=2; `Execution.Discovery.visit` d=0. Clusters:
HOLD-FQ-04, HOLD-R2-EXE-09. Source `UPProtocol/Thm/Execution/Discovery.lean:1764`
(verbatim). -/
namespace UPProtocol.Execution.Discovery.Controls.CIHeldP036
private def ha : Host := ⟨"a", by decide⟩
private def hb : Host := ⟨"b", by decide⟩
private def leaf : Site := { host := ha, parent := some hb }
private def parent : Site := { host := hb, parent := none }
private def a : Topic :=
  ⟨⟨"a", 1, 1, 1, 32768⟩, 32768, "A", "Event", ["front"], some 1, 0⟩
private def b : Topic :=
  { a with uri := { a.uri with resource := 32769 }, id := 32769, name := "B" }
private def svc : Uri := { a.uri with resource := 0 }
private def method : Uri := { svc with resource := 1 }
private def wildcard : Uri := ⟨"*", 1, 65535, 255, 65535⟩
private def findQ : Query :=
  { site := leaf, policy := fun _ => .visible, method := .find, pattern := some wildcard
    recursive := true, permitted := true, level := 1, ttl := 500 }
private def topics : Query := { findQ with method := .topics }
private def own (x : Topic) (writer := 1) (seq := 0) : Entry :=
  fromParent 0 0 0 (.topic x) .localAuth seq writer none writer
#guard (visit (start topics 0 [own a]) 1 (.failure false)).result == some (.error .unavailable)
end UPProtocol.Execution.Discovery.Controls.CIHeldP036

/-! #### P037 pins `Execution.Discovery.fromParent` d=0. Clusters: HOLD-FQ-05. Source
`UPProtocol/Thm/Execution/Discovery.lean:1791` (verbatim). -/
namespace UPProtocol.Execution.Discovery.Controls.CIHeldP037
private def a : Topic :=
  ⟨⟨"a", 1, 1, 1, 32768⟩, 32768, "A", "Event", ["front"], some 1, 0⟩
#guard !fresh 500 (fromParent 0 400 500 (.topic { a with ttl := 60 }))
end UPProtocol.Execution.Discovery.Controls.CIHeldP037

/-! #### P038 pins `Execution.Discovery.fromParent` d=0. Clusters: HOLD-FQ-05. Source
`UPProtocol/Thm/Execution/Discovery.lean:1792` (verbatim). -/
namespace UPProtocol.Execution.Discovery.Controls.CIHeldP038
private def a : Topic :=
  ⟨⟨"a", 1, 1, 1, 32768⟩, 32768, "A", "Event", ["front"], some 1, 0⟩
#guard !fresh 399 (fromParent 0 400 500 (.topic a))
end UPProtocol.Execution.Discovery.Controls.CIHeldP038

/-! #### P039 pins `Execution.Discovery.Entry.writerOutranks` d=1. Clusters: HOLD-FQ-05. Source
`UPProtocol/Thm/Execution/Discovery.lean:1802` (verbatim). -/
namespace UPProtocol.Execution.Discovery.Controls.CIHeldP039
private def a : Topic :=
  ⟨⟨"a", 1, 1, 1, 32768⟩, 32768, "A", "Event", ["front"], some 1, 0⟩
private def short : Entry :=
  fromParent 0 0 0 (.topic { a with ttl := 1 }) .childReplicated 2 7 none 7
private def renewed : Entry :=
  fromParent 501 501 0 (.topic { a with ttl := 5 }) .childReplicated 3 7 none 7
#guard !refreshEligible short { renewed with branchPriority := 0, updateSeq := 1 }
end UPProtocol.Execution.Discovery.Controls.CIHeldP039

/-! #### P040 pins `Execution.Discovery.grantsValid` d=2; `Execution.Discovery.pathValid` d=1;
`Execution.Discovery.resolveWith` d=0. Clusters: HOLD-FQ-04. Source
`UPProtocol/Thm/Execution/Discovery.lean:1821` (verbatim). -/
namespace UPProtocol.Execution.Discovery.Controls.CIHeldP040
private def ha : Host := ⟨"a", by decide⟩
private def hb : Host := ⟨"b", by decide⟩
private def leaf : Site := { host := ha, parent := some hb }
private def parent : Site := { host := hb, parent := none }
private def a : Topic :=
  ⟨⟨"a", 1, 1, 1, 32768⟩, 32768, "A", "Event", ["front"], some 1, 0⟩
private def b : Topic :=
  { a with uri := { a.uri with resource := 32769 }, id := 32769, name := "B" }
private def svc : Uri := { a.uri with resource := 0 }
private def method : Uri := { svc with resource := 1 }
private def wildcard : Uri := ⟨"*", 1, 65535, 255, 65535⟩
private def findQ : Query :=
  { site := leaf, policy := fun _ => .visible, method := .find, pattern := some wildcard
    recursive := true, permitted := true, level := 1, ttl := 500 }
private def topics : Query := { findQ with method := .topics }
private def cached : Entry := fromParent 0 0 5000 (.topic { a with ttl := 1 })
private def parentCopy : Entry := fromFreshParent 501 501 1000 (.topic { a with ttl := 5 })
private def wideQ : Query := { topics with recursive := false, ttl := 2000 }
#guard resolveWith (fun _ => some (.branch parentCopy)) wideQ 501 [cached] 1499 ==
  .error .unavailable
end UPProtocol.Execution.Discovery.Controls.CIHeldP040

/-! #### P041 pins `Execution.Discovery.allowed` d=2; `Execution.Discovery.grantsValid` d=2;
`Execution.Discovery.pathValid` d=1; `Execution.Discovery.resolveWith` d=0. Clusters: HOLD-
FQ-04, HOLD-POL-01. Source `UPProtocol/Thm/Execution/Discovery.lean:1825` (verbatim). -/
namespace UPProtocol.Execution.Discovery.Controls.CIHeldP041
private def ha : Host := ⟨"a", by decide⟩
private def hb : Host := ⟨"b", by decide⟩
private def leaf : Site := { host := ha, parent := some hb }
private def parent : Site := { host := hb, parent := none }
private def a : Topic :=
  ⟨⟨"a", 1, 1, 1, 32768⟩, 32768, "A", "Event", ["front"], some 1, 0⟩
private def b : Topic :=
  { a with uri := { a.uri with resource := 32769 }, id := 32769, name := "B" }
private def svc : Uri := { a.uri with resource := 0 }
private def method : Uri := { svc with resource := 1 }
private def wildcard : Uri := ⟨"*", 1, 65535, 255, 65535⟩
private def findQ : Query :=
  { site := leaf, policy := fun _ => .visible, method := .find, pattern := some wildcard
    recursive := true, permitted := true, level := 1, ttl := 500 }
private def topics : Query := { findQ with method := .topics }
private def service (u : Uri) : Entry := fromParent 0 0 0 (.service u) .localAuth
private def hit := service svc
private def wideQ : Query := { topics with recursive := false, ttl := 2000 }
#guard resolveWith (fun _ => none) wideQ 501 [{ hit with untilMs := some 500 }] 1499 ==
  .error .notFound
end UPProtocol.Execution.Discovery.Controls.CIHeldP041

/-! #### P042 pins `Execution.Discovery.resolve` d=0. Clusters: HOLD-FQ-04. Source
`UPProtocol/Thm/Execution/Discovery.lean:1827` (verbatim). -/
namespace UPProtocol.Execution.Discovery.Controls.CIHeldP042
private def ha : Host := ⟨"a", by decide⟩
private def hb : Host := ⟨"b", by decide⟩
private def leaf : Site := { host := ha, parent := some hb }
private def parent : Site := { host := hb, parent := none }
private def a : Topic :=
  ⟨⟨"a", 1, 1, 1, 32768⟩, 32768, "A", "Event", ["front"], some 1, 0⟩
private def b : Topic :=
  { a with uri := { a.uri with resource := 32769 }, id := 32769, name := "B" }
private def svc : Uri := { a.uri with resource := 0 }
private def method : Uri := { svc with resource := 1 }
private def wildcard : Uri := ⟨"*", 1, 65535, 255, 65535⟩
private def findQ : Query :=
  { site := leaf, policy := fun _ => .visible, method := .find, pattern := some wildcard
    recursive := true, permitted := true, level := 1, ttl := 500 }
private def topics : Query := { findQ with method := .topics }
private def own (x : Topic) (writer := 1) (seq := 0) : Entry :=
  fromParent 0 0 0 (.topic x) .localAuth seq writer none writer
private def recQ : Query := { topics with parentReconciliation := true }
private def cached : Entry := fromParent 0 0 5000 (.topic { a with ttl := 1 })
private def recRead : Query := { recQ with ttl := 2000 }
#guard resolve recRead 501 [cached, own b] 1499 == .data [.topic b]
end UPProtocol.Execution.Discovery.Controls.CIHeldP042

/-! #### P043 pins `Execution.Discovery.resolve` d=0. Clusters: HOLD-FQ-04. Source
`UPProtocol/Thm/Execution/Discovery.lean:1828` (verbatim). -/
namespace UPProtocol.Execution.Discovery.Controls.CIHeldP043
private def ha : Host := ⟨"a", by decide⟩
private def hb : Host := ⟨"b", by decide⟩
private def leaf : Site := { host := ha, parent := some hb }
private def parent : Site := { host := hb, parent := none }
private def a : Topic :=
  ⟨⟨"a", 1, 1, 1, 32768⟩, 32768, "A", "Event", ["front"], some 1, 0⟩
private def b : Topic :=
  { a with uri := { a.uri with resource := 32769 }, id := 32769, name := "B" }
private def svc : Uri := { a.uri with resource := 0 }
private def method : Uri := { svc with resource := 1 }
private def wildcard : Uri := ⟨"*", 1, 65535, 255, 65535⟩
private def findQ : Query :=
  { site := leaf, policy := fun _ => .visible, method := .find, pattern := some wildcard
    recursive := true, permitted := true, level := 1, ttl := 500 }
private def topics : Query := { findQ with method := .topics }
private def recQ : Query := { topics with parentReconciliation := true }
private def cached : Entry := fromParent 0 0 5000 (.topic { a with ttl := 1 })
private def recRead : Query := { recQ with ttl := 2000 }
#guard resolve recRead 501 [cached] 1499 == .error .notFound
end UPProtocol.Execution.Discovery.Controls.CIHeldP043

/-! #### P044 pins `Execution.Discovery.Entry.writerOutranks` d=2; `Execution.Discovery.bestForKey`
d=1; `Execution.Discovery.branchRows` d=2; `Execution.Discovery.upwardCandidates` d=1;
`Execution.Discovery.upwardWinner` d=0. Clusters: HOLD-FQ-05. Source
`UPProtocol/Thm/Execution/Discovery.lean:1850` (verbatim). -/
namespace UPProtocol.Execution.Discovery.Controls.CIHeldP044
private def hb : Host := ⟨"b", by decide⟩
private def parent : Site := { host := hb, parent := none }
private def a : Topic :=
  ⟨⟨"a", 1, 1, 1, 32768⟩, 32768, "A", "Event", ["front"], some 1, 0⟩
private def b : Topic :=
  { a with uri := { a.uri with resource := 32769 }, id := 32769, name := "B" }
private def own (x : Topic) (writer := 1) (seq := 0) : Entry :=
  fromParent 0 0 0 (.topic x) .localAuth seq writer none writer
#guard (upwardWinner parent 0 a.uri [own a]).map Entry.key == some a.uri
end UPProtocol.Execution.Discovery.Controls.CIHeldP044

/-! #### P045 pins `Execution.Discovery.reconcile` d=0; `Execution.Discovery.replaceScope` d=1;
`Execution.Discovery.retryScope` d=1; `Execution.Discovery.superseded` d=1. Clusters:
HOLD-R2-EXE-11. Source `UPProtocol/Thm/Execution/Discovery.lean:1945` (verbatim). -/
namespace UPProtocol.Execution.Discovery.Controls.CIHeldP045
private def ha : Host := ⟨"a", by decide⟩
private def hb : Host := ⟨"b", by decide⟩
private def leaf : Site := { host := ha, parent := some hb }
private def parent : Site := { host := hb, parent := none }
private def a : Topic :=
  ⟨⟨"a", 1, 1, 1, 32768⟩, 32768, "A", "Event", ["front"], some 1, 0⟩
private def b : Topic :=
  { a with uri := { a.uri with resource := 32769 }, id := 32769, name := "B" }
private def emptyNode : Registry := { site := leaf }
private def token := beginSync emptyNode 7 hb a.uri
#guard (reconcile token 1001 emptyNode (.success token [{ a with ttl := 1 }] true 1)).rows == []
end UPProtocol.Execution.Discovery.Controls.CIHeldP045

/-! #### P046 pins `Execution.Discovery.reconcile` d=0; `Execution.Discovery.replaceScope` d=1;
`Execution.Discovery.retryScope` d=1; `Execution.Discovery.superseded` d=1. Clusters:
HOLD-R2-EXE-11. Source `UPProtocol/Thm/Execution/Discovery.lean:1946` (verbatim). -/
namespace UPProtocol.Execution.Discovery.Controls.CIHeldP046
private def ha : Host := ⟨"a", by decide⟩
private def hb : Host := ⟨"b", by decide⟩
private def leaf : Site := { host := ha, parent := some hb }
private def parent : Site := { host := hb, parent := none }
private def a : Topic :=
  ⟨⟨"a", 1, 1, 1, 32768⟩, 32768, "A", "Event", ["front"], some 1, 0⟩
private def b : Topic :=
  { a with uri := { a.uri with resource := 32769 }, id := 32769, name := "B" }
private def emptyNode : Registry := { site := leaf }
private def token := beginSync emptyNode 7 hb a.uri
#guard (reconcile token 500 emptyNode (.success token [a] true 1 (some 500))).rows.map Row.expires
  == [some 501]
end UPProtocol.Execution.Discovery.Controls.CIHeldP046

/-! #### P047 pins `Execution.Discovery.Link.step` d=0. Clusters: (governed only). Source
`UPProtocol/Thm/Execution/Discovery.lean:1997` (Wave 0A hand-written pin in that file
context). -/
namespace UPProtocol.Execution.Discovery.Controls.CIHeldP047
private def ha : Host := ⟨"a", by decide⟩
private def hb : Host := ⟨"b", by decide⟩
private def leaf : Site := { host := ha, parent := some hb }
private def parent : Site := { host := hb, parent := none }
private def a : Topic :=
  ⟨⟨"a", 1, 1, 1, 32768⟩, 32768, "A", "Event", ["front"], some 1, 0⟩
private def b : Topic :=
  { a with uri := { a.uri with resource := 32769 }, id := 32769, name := "B" }
private def denied : Topic := { a with permission := some 3 }
private def emptyNode : Registry := { site := leaf }
private def root : Registry := { site := parent }
private def child : Writer := ⟨7, ["a", "b"], true, false⟩
private def child2 : Writer := { child with id := 8 }
private def push (s : Registry) (w : Writer) (t : Nat) (x : Topic) :=
  (replicate true w t none [.put x] s).2
private def link (s : Registry) : Link := ⟨s, root, child⟩
private def first := push emptyNode child2 0 a
private def sent := (link first).transmit 0 (some 0) 0 a.uri
-- Link.step: a non-root sender's `.send` equals `transmit`; `.write` replicates; a root is inert.
#guard ((link first).step (.send 0 (some 0) 0 a.uri)).parent.rows == sent.parent.rows &&
  ((link first).step (.send 0 (some 0) 0 a.uri)).parent.rows.map Row.info == [a] &&
  ((link first).step (.send 0 (some 0) 0 a.uri)).sender.upward.isEmpty &&
  ((⟨root, root, child⟩ : Link).step (.send 0 (some 0) 0 a.uri)).parent.rows.isEmpty &&
  ((link first).step (.write child2 1 none [.put denied])).sender.rows.map Row.info == [denied]
end UPProtocol.Execution.Discovery.Controls.CIHeldP047

/-! #### P048 pins `Execution.Subscription.acceptJoin` d=2; `Execution.Subscription.aggregate` d=1;
`Execution.Subscription.applyPeer` d=1; `Execution.Subscription.decisionTime` d=2;
`Execution.Subscription.issue` d=1; `Execution.Subscription.needsStart` d=3;
`Execution.Subscription.newCall` d=2; `Execution.Subscription.reply` d=1;
`Execution.Subscription.reset` d=1; `Execution.Subscription.retry` d=1;
`Execution.Subscription.settleStop` d=2; `Execution.Subscription.step` d=0. Clusters: HOLD-
FQ-11, HOLD-POL-03, HOLD-R2-EXE-06. Source `UPProtocol/Thm/Execution/Service.lean:207`
(verbatim). -/
namespace UPProtocol.Execution.Subscription.CIHeldP048
private def legacy : Policy := { version := .v3 }
private def survivor := run legacy [.join 1 {}, .join 2 {}, .leave 1]
#guard ((schedule legacy 5 survivor).foldl (step legacy) survivor).next = 7
end UPProtocol.Execution.Subscription.CIHeldP048

/-! #### P049 pins `Execution.Subscription.Policy.activate` d=1;
`Execution.Subscription.Policy.rpcDeadline` d=1. Clusters: HOLD-FQ-11, HOLD-POL-03. Source
`UPProtocol/Thm/Execution/Subscription.lean:1595` (verbatim). -/
namespace UPProtocol.Execution.Subscription.CIHeldP049
private def shortLease : Options := { expiry := some 5 }
private def bounded4 : Policy := { indefinite := false }
private def deniedTime (e : Event) : Bool :=
  (runChecked bounded4 [.join 1 shortLease, e]).toOption.any fun s =>
    s.log.getLast? == some (.error .invalidArgument) && s.holders.map Holder.options ==
      [shortLease] && wireSends s == [0] && s.handleBindings.length == 1
#guard deniedTime (.joinWire 1 none (some (0, 1)) none)
end UPProtocol.Execution.Subscription.CIHeldP049

/-! #### P050 pins `Execution.Subscription.Policy.activate` d=1. Clusters: HOLD-FQ-11, HOLD-POL-03.
Source `UPProtocol/Thm/Execution/Subscription.lean:1596` (verbatim). -/
namespace UPProtocol.Execution.Subscription.CIHeldP050
private def shortLease : Options := { expiry := some 5 }
private def bounded4 : Policy := { indefinite := false }
private def deniedTime (e : Event) : Bool :=
  (runChecked bounded4 [.join 1 shortLease, e]).toOption.any fun s =>
    s.log.getLast? == some (.error .invalidArgument) && s.holders.map Holder.options ==
      [shortLease] && wireSends s == [0] && s.handleBindings.length == 1
#guard deniedTime (.join 2 { expiry := some 253402300800000 })
end UPProtocol.Execution.Subscription.CIHeldP050

/-! #### P051 pins `Execution.Subscription.Policy` d=0. Clusters: HOLD-POL-03. Source
`UPProtocol/Thm/Execution/Subscription.lean:1637` (verbatim). -/
namespace UPProtocol.Execution.Subscription.CIHeldP051
private def terminal : Policy := { host := "b" }
#guard (run terminal [.join 65535 {}]).holders.isEmpty
end UPProtocol.Execution.Subscription.CIHeldP051

/-! #### P052 pins `Execution.Subscription.acceptJoin` d=2; `Execution.Subscription.aggregate` d=1;
`Execution.Subscription.applyPeer` d=1; `Execution.Subscription.decisionTime` d=2;
`Execution.Subscription.needsStart` d=3; `Execution.Subscription.reply` d=1;
`Execution.Subscription.reset` d=1; `Execution.Subscription.retry` d=1;
`Execution.Subscription.settleStop` d=2; `Execution.Subscription.step` d=0. Clusters: HOLD-
FQ-11, HOLD-POL-03, HOLD-R2-EXE-06. Source `UPProtocol/Thm/Execution/Subscription.lean:1727`
(verbatim). -/
namespace UPProtocol.Execution.Subscription.CIHeldP052
private def dflt : Policy := {}
private def oldEpisode (p : Policy) := run p [.join 1 {}, .leave 1, .join 2 {}]
#guard (step dflt (oldEpisode dflt) (.reply 0 (Reply.ok dflt .active))).read 2 = .pending
end UPProtocol.Execution.Subscription.CIHeldP052

/-! #### P053 pins `Execution.Subscription.Policy.timeout` d=2; `Execution.Subscription.encodeCall`
d=1; `Execution.Subscription.issue` d=0; `Execution.Subscription.newCall` d=1. Clusters:
HOLD-FQ-11, HOLD-POL-03. Source `UPProtocol/Thm/Execution/Subscription.lean:1728`
(verbatim). -/
namespace UPProtocol.Execution.Subscription.CIHeldP053
#guard (issue { peerInstance := 0 } {} .start {}).log = [.error .invalidArgument]
end UPProtocol.Execution.Subscription.CIHeldP053

/-! #### P054 pins `Profile.Transport.ReturnBank.pullCall` d=0. Clusters: HOLD-FQ-07. Source
`UPProtocol/Thm/Profile/Transport/ReturnBank.lean:3236` (verbatim). -/
namespace UPProtocol.Profile.Transport.ReturnBank.CIHeldP054
open UPProtocol.Transport
open UPProtocol.Transport.Iceoryx2
open UPProtocol.Profile.Transport.Iceoryx2
private def pullRoute : Route :=
  { number := 7, source := ⟨"device1", 0x3BA, 1, 3, 0x9876⟩, storage := .zeroCopy,
    maxBytes := 2, depth := 2, slots := 3, alignment := 1 }
private def pullLimits : Limits := { metadata := 1, payload := 2, alignment := 1 }
private def refusedFrame : Frame := ⟨8, header .littleEndian ⟨0, 0, 0, 1⟩, 64, [0]⟩
private def admittedFrame : Frame := ⟨8, header .littleEndian ⟨1, 1, 1, 1⟩, 64, [1, 8]⟩
private def pullDecode : Bytes → Option Metadata.Decoded := fun _ =>
  let m : Message :=
    { id := ⟨0x03E87000, 0x8000000000000001⟩, source := ⟨"device1", 0x3BA, 1, 3, 0x9876⟩,
      kind := .publish, encoding := some 0 }
  some { attributes := m, present := some true }
private def pullFetch (refusals : Nat) : Nat → Frame :=
  fun id => if id < refusals then refusedFrame else admittedFrame
private def channelFor (r : Nat) (delivery : Delivery := .pull)
    (methods : List Delivery := [.pull]) (depth : Nat := pullRoute.depth) :
    Option BoundChannel := do
  let ph ← Routes.admitProfileRoute .receive { pullRoute with number := r, delivery, depth }
    { storage := .zeroCopy, methods }
  let decode := fun bytes => if bytes == [0] then none else pullDecode bytes
  (BoundChannel.bind ph pullLimits decode).toOption
private def setup (h active : Nat) (budgets : List (Nat × Nat)) : EndpointProvision :=
  { activeEndpoints := active, extraEndpoints := 2 * h, routeBudgets := budgets,
    aggregateH := h, bounds := ⟨2, 3, 3⟩, subStorage := 100, retStorage := 100 }
private def receiver (h active : Nat) (budgets : List (Nat × Nat)) (work : Nat) :
    Option PullReceiver := do
  let bindings ← budgets.mapM fun p => do
    let ch ← channelFor p.1
    return (⟨ch, work⟩ : PullBinding)
  (provisionPull (setup h active budgets) bindings).toOption
private def arrival (j : Nat := 0) (r : Nat := 7) : Event :=
  { actor := .transport, action := .arrive, endpoint := ⟨j, 0⟩, route := some r }
private def queued (h work : Nat) (budgets : List (Nat × Nat)) (n : Nat) :
    Option PullReceiver := do
  let rx ← receiver h 1 budgets work
  return (List.replicate n (arrival 0)).foldl PullReceiver.step rx
private def delivered : Except UCode (Option Message) → Bool
  | .ok (some _) => true
  | _ => false
#guard (queued 2 2 [(7, 2)] 2).any fun rx => delivered (pullCall rx 7 (pullFetch 1)).1
end UPProtocol.Profile.Transport.ReturnBank.CIHeldP054

/-! #### P055 pins `Profile.Transport.ReturnBank.eligible` d=4;
`Profile.Transport.ReturnBank.examine` d=2; `Profile.Transport.ReturnBank.selectRoute` d=3.
Clusters: HOLD-FQ-07. Source `UPProtocol/Thm/Profile/Transport/ReturnBank.lean:3237`
(verbatim). -/
namespace UPProtocol.Profile.Transport.ReturnBank.CIHeldP055
open UPProtocol.Transport
open UPProtocol.Transport.Iceoryx2
open UPProtocol.Profile.Transport.Iceoryx2
private def pullRoute : Route :=
  { number := 7, source := ⟨"device1", 0x3BA, 1, 3, 0x9876⟩, storage := .zeroCopy,
    maxBytes := 2, depth := 2, slots := 3, alignment := 1 }
private def pullLimits : Limits := { metadata := 1, payload := 2, alignment := 1 }
private def refusedFrame : Frame := ⟨8, header .littleEndian ⟨0, 0, 0, 1⟩, 64, [0]⟩
private def admittedFrame : Frame := ⟨8, header .littleEndian ⟨1, 1, 1, 1⟩, 64, [1, 8]⟩
private def pullDecode : Bytes → Option Metadata.Decoded := fun _ =>
  let m : Message :=
    { id := ⟨0x03E87000, 0x8000000000000001⟩, source := ⟨"device1", 0x3BA, 1, 3, 0x9876⟩,
      kind := .publish, encoding := some 0 }
  some { attributes := m, present := some true }
private def pullFetch (refusals : Nat) : Nat → Frame :=
  fun id => if id < refusals then refusedFrame else admittedFrame
private def channelFor (r : Nat) (delivery : Delivery := .pull)
    (methods : List Delivery := [.pull]) (depth : Nat := pullRoute.depth) :
    Option BoundChannel := do
  let ph ← Routes.admitProfileRoute .receive { pullRoute with number := r, delivery, depth }
    { storage := .zeroCopy, methods }
  let decode := fun bytes => if bytes == [0] then none else pullDecode bytes
  (BoundChannel.bind ph pullLimits decode).toOption
private def setup (h active : Nat) (budgets : List (Nat × Nat)) : EndpointProvision :=
  { activeEndpoints := active, extraEndpoints := 2 * h, routeBudgets := budgets,
    aggregateH := h, bounds := ⟨2, 3, 3⟩, subStorage := 100, retStorage := 100 }
private def receiver (h active : Nat) (budgets : List (Nat × Nat)) (work : Nat) :
    Option PullReceiver := do
  let bindings ← budgets.mapM fun p => do
    let ch ← channelFor p.1
    return (⟨ch, work⟩ : PullBinding)
  (provisionPull (setup h active budgets) bindings).toOption
private def arrival (j : Nat := 0) (r : Nat := 7) : Event :=
  { actor := .transport, action := .arrive, endpoint := ⟨j, 0⟩, route := some r }
private def queued (h work : Nat) (budgets : List (Nat × Nat)) (n : Nat) :
    Option PullReceiver := do
  let rx ← receiver h 1 budgets work
  return (List.replicate n (arrival 0)).foldl PullReceiver.step rx
#guard (queued 1 3 [(7, 1)] 2).any fun rx =>
  (pullTrace rx 7 (pullFetch 1)).stop == .hExhausted
end UPProtocol.Profile.Transport.ReturnBank.CIHeldP055

/-! #### P056 pins `Profile.Transport.ReturnBank.eligible` d=4;
`Profile.Transport.ReturnBank.examine` d=2; `Profile.Transport.ReturnBank.selectRoute` d=3.
Clusters: HOLD-FQ-07. Source `UPProtocol/Thm/Profile/Transport/ReturnBank.lean:3239`
(verbatim). -/
namespace UPProtocol.Profile.Transport.ReturnBank.CIHeldP056
open UPProtocol.Transport
open UPProtocol.Transport.Iceoryx2
open UPProtocol.Profile.Transport.Iceoryx2
private def pullRoute : Route :=
  { number := 7, source := ⟨"device1", 0x3BA, 1, 3, 0x9876⟩, storage := .zeroCopy,
    maxBytes := 2, depth := 2, slots := 3, alignment := 1 }
private def pullLimits : Limits := { metadata := 1, payload := 2, alignment := 1 }
private def refusedFrame : Frame := ⟨8, header .littleEndian ⟨0, 0, 0, 1⟩, 64, [0]⟩
private def admittedFrame : Frame := ⟨8, header .littleEndian ⟨1, 1, 1, 1⟩, 64, [1, 8]⟩
private def pullDecode : Bytes → Option Metadata.Decoded := fun _ =>
  let m : Message :=
    { id := ⟨0x03E87000, 0x8000000000000001⟩, source := ⟨"device1", 0x3BA, 1, 3, 0x9876⟩,
      kind := .publish, encoding := some 0 }
  some { attributes := m, present := some true }
private def pullFetch (refusals : Nat) : Nat → Frame :=
  fun id => if id < refusals then refusedFrame else admittedFrame
private def channelFor (r : Nat) (delivery : Delivery := .pull)
    (methods : List Delivery := [.pull]) (depth : Nat := pullRoute.depth) :
    Option BoundChannel := do
  let ph ← Routes.admitProfileRoute .receive { pullRoute with number := r, delivery, depth }
    { storage := .zeroCopy, methods }
  let decode := fun bytes => if bytes == [0] then none else pullDecode bytes
  (BoundChannel.bind ph pullLimits decode).toOption
private def setup (h active : Nat) (budgets : List (Nat × Nat)) : EndpointProvision :=
  { activeEndpoints := active, extraEndpoints := 2 * h, routeBudgets := budgets,
    aggregateH := h, bounds := ⟨2, 3, 3⟩, subStorage := 100, retStorage := 100 }
private def receiver (h active : Nat) (budgets : List (Nat × Nat)) (work : Nat) :
    Option PullReceiver := do
  let bindings ← budgets.mapM fun p => do
    let ch ← channelFor p.1
    return (⟨ch, work⟩ : PullBinding)
  (provisionPull (setup h active budgets) bindings).toOption
private def arrival (j : Nat := 0) (r : Nat := 7) : Event :=
  { actor := .transport, action := .arrive, endpoint := ⟨j, 0⟩, route := some r }
private def queued (h work : Nat) (budgets : List (Nat × Nat)) (n : Nat) :
    Option PullReceiver := do
  let rx ← receiver h 1 budgets work
  return (List.replicate n (arrival 0)).foldl PullReceiver.step rx
private def queuedIds (b : Bank) (i : Nat := 0) : List Nat :=
  (b.endpoints[i]?.map (fun e => e.incoming.map Prod.fst)).getD []
#guard (queued 2 1 [(7, 2)] 2).any fun rx =>
  let t := pullTrace rx 7 (pullFetch 1)
  t.stop == .workLimit && queuedIds t.bank 0 == [1] && hCredit t.bank
end UPProtocol.Profile.Transport.ReturnBank.CIHeldP056

/-! #### P057 pins `Profile.Transport.ReturnBank.acquireSample` d=1;
`Profile.Transport.ReturnBank.propose` d=0. Clusters: HOLD-FQ-07. Source
`UPProtocol/Thm/Profile/Transport/ReturnBank.lean:3247` (verbatim). -/
namespace UPProtocol.Profile.Transport.ReturnBank.CIHeldP057
open UPProtocol.Transport
open UPProtocol.Transport.Iceoryx2
open UPProtocol.Profile.Transport.Iceoryx2
private def pullRoute : Route :=
  { number := 7, source := ⟨"device1", 0x3BA, 1, 3, 0x9876⟩, storage := .zeroCopy,
    maxBytes := 2, depth := 2, slots := 3, alignment := 1 }
private def pullLimits : Limits := { metadata := 1, payload := 2, alignment := 1 }
private def refusedFrame : Frame := ⟨8, header .littleEndian ⟨0, 0, 0, 1⟩, 64, [0]⟩
private def admittedFrame : Frame := ⟨8, header .littleEndian ⟨1, 1, 1, 1⟩, 64, [1, 8]⟩
private def pullDecode : Bytes → Option Metadata.Decoded := fun _ =>
  let m : Message :=
    { id := ⟨0x03E87000, 0x8000000000000001⟩, source := ⟨"device1", 0x3BA, 1, 3, 0x9876⟩,
      kind := .publish, encoding := some 0 }
  some { attributes := m, present := some true }
private def pullFetch (refusals : Nat) : Nat → Frame :=
  fun id => if id < refusals then refusedFrame else admittedFrame
private def channelFor (r : Nat) (delivery : Delivery := .pull)
    (methods : List Delivery := [.pull]) (depth : Nat := pullRoute.depth) :
    Option BoundChannel := do
  let ph ← Routes.admitProfileRoute .receive { pullRoute with number := r, delivery, depth }
    { storage := .zeroCopy, methods }
  let decode := fun bytes => if bytes == [0] then none else pullDecode bytes
  (BoundChannel.bind ph pullLimits decode).toOption
private def setup (h active : Nat) (budgets : List (Nat × Nat)) : EndpointProvision :=
  { activeEndpoints := active, extraEndpoints := 2 * h, routeBudgets := budgets,
    aggregateH := h, bounds := ⟨2, 3, 3⟩, subStorage := 100, retStorage := 100 }
private def receiver (h active : Nat) (budgets : List (Nat × Nat)) (work : Nat) :
    Option PullReceiver := do
  let bindings ← budgets.mapM fun p => do
    let ch ← channelFor p.1
    return (⟨ch, work⟩ : PullBinding)
  (provisionPull (setup h active budgets) bindings).toOption
private def arrival (j : Nat := 0) (r : Nat := 7) : Event :=
  { actor := .transport, action := .arrive, endpoint := ⟨j, 0⟩, route := some r }
private def queued (h work : Nat) (budgets : List (Nat × Nat)) (n : Nat) :
    Option PullReceiver := do
  let rx ← receiver h 1 budgets work
  return (List.replicate n (arrival 0)).foldl PullReceiver.step rx
private def isEmptyResult : Except UCode (Option Message) → Bool
  | .ok none => true
  | _ => false
private def queuedIds (b : Bank) (i : Nat := 0) : List Nat :=
  (b.endpoints[i]?.map (fun e => e.incoming.map Prod.fst)).getD []
private def ledger (b : Bank) :=
  (b.capacity, b.slots, b.activeLimit, b.extraLimit, b.routeBudgets, b.bounds, b.reserved,
    b.refusals, b.cells, b.endpoints, b.next, b.debits, b.arrivals, b.origins, b.archived,
    b.repayments)
#guard (queued 2 3 [(7, 1), (8, 1)] 2).any fun rx =>
  let t := pullTrace rx 7 (pullFetch 1)
  let a := (pullCall rx 7 (pullFetch 1)).2
  let (o, b) := pullCall a 8 (pullFetch 0)
  t.stop == .routeExhausted && hCredit a.bank && routeCredit a.bank 8 &&
    isEmptyResult o && ledger b.bank == ledger a.bank && queuedIds a.bank 0 == [1] &&
    (propose rx.bank (arrival 0 9)).isNone &&
    (propose rx.bank { actor := .transport, action := .arrive }).isNone
end UPProtocol.Profile.Transport.ReturnBank.CIHeldP057

/-! #### P058 pins `Profile.Transport.ReturnBank.acquireSample` d=1;
`Profile.Transport.ReturnBank.propose` d=0; `Profile.Transport.ReturnBank.receiveHead` d=0.
Clusters: HOLD-FQ-07. Source `UPProtocol/Thm/Profile/Transport/ReturnBank.lean:3274`
(verbatim). -/
namespace UPProtocol.Profile.Transport.ReturnBank.CIHeldP058
open UPProtocol.Transport
open UPProtocol.Transport.Iceoryx2
open UPProtocol.Profile.Transport.Iceoryx2
private def pullRoute : Route :=
  { number := 7, source := ⟨"device1", 0x3BA, 1, 3, 0x9876⟩, storage := .zeroCopy,
    maxBytes := 2, depth := 2, slots := 3, alignment := 1 }
private def pullLimits : Limits := { metadata := 1, payload := 2, alignment := 1 }
private def refusedFrame : Frame := ⟨8, header .littleEndian ⟨0, 0, 0, 1⟩, 64, [0]⟩
private def admittedFrame : Frame := ⟨8, header .littleEndian ⟨1, 1, 1, 1⟩, 64, [1, 8]⟩
private def pullDecode : Bytes → Option Metadata.Decoded := fun _ =>
  let m : Message :=
    { id := ⟨0x03E87000, 0x8000000000000001⟩, source := ⟨"device1", 0x3BA, 1, 3, 0x9876⟩,
      kind := .publish, encoding := some 0 }
  some { attributes := m, present := some true }
private def pullFetch (refusals : Nat) : Nat → Frame :=
  fun id => if id < refusals then refusedFrame else admittedFrame
private def channelFor (r : Nat) (delivery : Delivery := .pull)
    (methods : List Delivery := [.pull]) (depth : Nat := pullRoute.depth) :
    Option BoundChannel := do
  let ph ← Routes.admitProfileRoute .receive { pullRoute with number := r, delivery, depth }
    { storage := .zeroCopy, methods }
  let decode := fun bytes => if bytes == [0] then none else pullDecode bytes
  (BoundChannel.bind ph pullLimits decode).toOption
private def setup (h active : Nat) (budgets : List (Nat × Nat)) : EndpointProvision :=
  { activeEndpoints := active, extraEndpoints := 2 * h, routeBudgets := budgets,
    aggregateH := h, bounds := ⟨2, 3, 3⟩, subStorage := 100, retStorage := 100 }
private def receiver (h active : Nat) (budgets : List (Nat × Nat)) (work : Nat) :
    Option PullReceiver := do
  let bindings ← budgets.mapM fun p => do
    let ch ← channelFor p.1
    return (⟨ch, work⟩ : PullBinding)
  (provisionPull (setup h active budgets) bindings).toOption
private def arrival (j : Nat := 0) (r : Nat := 7) : Event :=
  { actor := .transport, action := .arrive, endpoint := ⟨j, 0⟩, route := some r }
private def queued (h work : Nat) (budgets : List (Nat × Nat)) (n : Nat) :
    Option PullReceiver := do
  let rx ← receiver h 1 budgets work
  return (List.replicate n (arrival 0)).foldl PullReceiver.step rx
#guard (queued 2 1 [(7, 1), (8, 1)] 1).any fun rx =>
  outcome rx.bank { actor := .transport, action := .debit } == .disabled &&
    (rx.resolve 7).toOption.any fun t =>
      (reserveOwner rx.bank 0 8).any fun a =>
        (acquireOwner a 0 ⟨0, 0⟩).isNone &&
        (receiveHead a 0 ⟨0, 0⟩ t.entry.channel.handle.route.number (pullFetch 0)).isNone &&
        (propose a { actor := .transport, action := .pop }).isNone
end UPProtocol.Profile.Transport.ReturnBank.CIHeldP058

/-! #### P059 pins `Profile.Transport.ReturnBank.provisionEndpoints` d=0. Clusters: (governed only).
Source `UPProtocol/Thm/Profile/Transport/ReturnBank.lean:3295` (verbatim). -/
namespace UPProtocol.Profile.Transport.ReturnBank.CIHeldP059
open UPProtocol.Transport
open UPProtocol.Transport.Iceoryx2
open UPProtocol.Profile.Transport.Iceoryx2
private def p08 : EndpointProvision :=
  { activeEndpoints := 1, extraEndpoints := 2, routeBudgets := [(7, 1)], aggregateH := 1,
    bounds := ⟨1, 1, 1⟩, subStorage := 3, retStorage := 3 }
#guard (provisionEndpoints { p08 with bounds := ⟨1, 2, 2⟩, retStorage := 6 }).isOk
end UPProtocol.Profile.Transport.ReturnBank.CIHeldP059

/-! #### P060 pins `Profile.Transport.ReturnBank.receiveHead` d=0. Clusters: HOLD-FQ-07. Source
`UPProtocol/Thm/Profile/Transport/ReturnBank.lean:3440` (verbatim). -/
namespace UPProtocol.Profile.Transport.ReturnBank.CIHeldP060
open UPProtocol.Transport
open UPProtocol.Transport.Iceoryx2
open UPProtocol.Profile.Transport.Iceoryx2
private def pullRoute : Route :=
  { number := 7, source := ⟨"device1", 0x3BA, 1, 3, 0x9876⟩, storage := .zeroCopy,
    maxBytes := 2, depth := 2, slots := 3, alignment := 1 }
private def pullLimits : Limits := { metadata := 1, payload := 2, alignment := 1 }
private def refusedFrame : Frame := ⟨8, header .littleEndian ⟨0, 0, 0, 1⟩, 64, [0]⟩
private def admittedFrame : Frame := ⟨8, header .littleEndian ⟨1, 1, 1, 1⟩, 64, [1, 8]⟩
private def pullDecode : Bytes → Option Metadata.Decoded := fun _ =>
  let m : Message :=
    { id := ⟨0x03E87000, 0x8000000000000001⟩, source := ⟨"device1", 0x3BA, 1, 3, 0x9876⟩,
      kind := .publish, encoding := some 0 }
  some { attributes := m, present := some true }
private def pullFetch (refusals : Nat) : Nat → Frame :=
  fun id => if id < refusals then refusedFrame else admittedFrame
private def channelFor (r : Nat) (delivery : Delivery := .pull)
    (methods : List Delivery := [.pull]) (depth : Nat := pullRoute.depth) :
    Option BoundChannel := do
  let ph ← Routes.admitProfileRoute .receive { pullRoute with number := r, delivery, depth }
    { storage := .zeroCopy, methods }
  let decode := fun bytes => if bytes == [0] then none else pullDecode bytes
  (BoundChannel.bind ph pullLimits decode).toOption
private def setup (h active : Nat) (budgets : List (Nat × Nat)) : EndpointProvision :=
  { activeEndpoints := active, extraEndpoints := 2 * h, routeBudgets := budgets,
    aggregateH := h, bounds := ⟨2, 3, 3⟩, subStorage := 100, retStorage := 100 }
private def arrival (j : Nat := 0) (r : Nat := 7) : Event :=
  { actor := .transport, action := .arrive, endpoint := ⟨j, 0⟩, route := some r }
private def delivered : Except UCode (Option Message) → Bool
  | .ok (some _) => true
  | _ => false
private def isEmptyResult : Except UCode (Option Message) → Bool
  | .ok none => true
  | _ => false
private def decoderIsolation : Bool :=
  (channelFor 7).any fun ch =>
    let bind := fun (channel : BoundChannel) =>
      (provisionPull (setup 1 1 [(7, 1)]) [⟨channel, 1⟩]).toOption
    let read := fun (rx : PullReceiver) => do
      let a ← reserveOwner (rx.step (arrival 0)).bank 0 7
      let b ← acquireOwner a 0 ⟨0, 0⟩
      receiveHead b 0 ⟨0, 0⟩ 7 (pullFetch 0)
    (bind ch).any fun yes =>
      (bind { ch with decode := fun _ => none }).any fun no =>
        (read yes).any (fun (m, a) => m.isSome && a.refusals.isEmpty) &&
        (read no).any (fun (m, a) => m.isNone && a.refusals.length == 1) &&
        delivered (pullCall (yes.step (arrival 0)) 7 (pullFetch 0)).1 &&
        isEmptyResult (pullCall (no.step (arrival 0)) 7 (pullFetch 0)).1
#guard decoderIsolation
end UPProtocol.Profile.Transport.ReturnBank.CIHeldP060

/-! #### P061 pins `Profile.Transport.ReturnBank.routeBudgetOk` d=1. Clusters: (governed only).
Source `UPProtocol/Thm/Profile/Transport/ReturnBank.lean:3443` (verbatim). -/
namespace UPProtocol.Profile.Transport.ReturnBank.CIHeldP061
open UPProtocol.Transport
open UPProtocol.Transport.Iceoryx2
open UPProtocol.Profile.Transport.Iceoryx2
private def pullRoute : Route :=
  { number := 7, source := ⟨"device1", 0x3BA, 1, 3, 0x9876⟩, storage := .zeroCopy,
    maxBytes := 2, depth := 2, slots := 3, alignment := 1 }
private def pullLimits : Limits := { metadata := 1, payload := 2, alignment := 1 }
private def refusedFrame : Frame := ⟨8, header .littleEndian ⟨0, 0, 0, 1⟩, 64, [0]⟩
private def admittedFrame : Frame := ⟨8, header .littleEndian ⟨1, 1, 1, 1⟩, 64, [1, 8]⟩
private def pullDecode : Bytes → Option Metadata.Decoded := fun _ =>
  let m : Message :=
    { id := ⟨0x03E87000, 0x8000000000000001⟩, source := ⟨"device1", 0x3BA, 1, 3, 0x9876⟩,
      kind := .publish, encoding := some 0 }
  some { attributes := m, present := some true }
private def pullFetch (refusals : Nat) : Nat → Frame :=
  fun id => if id < refusals then refusedFrame else admittedFrame
private def channelFor (r : Nat) (delivery : Delivery := .pull)
    (methods : List Delivery := [.pull]) (depth : Nat := pullRoute.depth) :
    Option BoundChannel := do
  let ph ← Routes.admitProfileRoute .receive { pullRoute with number := r, delivery, depth }
    { storage := .zeroCopy, methods }
  let decode := fun bytes => if bytes == [0] then none else pullDecode bytes
  (BoundChannel.bind ph pullLimits decode).toOption
private def setup (h active : Nat) (budgets : List (Nat × Nat)) : EndpointProvision :=
  { activeEndpoints := active, extraEndpoints := 2 * h, routeBudgets := budgets,
    aggregateH := h, bounds := ⟨2, 3, 3⟩, subStorage := 100, retStorage := 100 }
private def receiver (h active : Nat) (budgets : List (Nat × Nat)) (work : Nat) :
    Option PullReceiver := do
  let bindings ← budgets.mapM fun p => do
    let ch ← channelFor p.1
    return (⟨ch, work⟩ : PullBinding)
  (provisionPull (setup h active budgets) bindings).toOption
private def arrival (j : Nat := 0) (r : Nat := 7) : Event :=
  { actor := .transport, action := .arrive, endpoint := ⟨j, 0⟩, route := some r }
private def queued (h work : Nat) (budgets : List (Nat × Nat)) (n : Nat) :
    Option PullReceiver := do
  let rx ← receiver h 1 budgets work
  return (List.replicate n (arrival 0)).foldl PullReceiver.step rx
#guard (queued 2 2 [(7, 1), (8, 1)] 1).any fun rx =>
  rx.bank.endpoints[0]?.any fun e =>
    let wrong := setEndpoint rx.bank 0 { e with incoming := [(0, some 8)] }
    let a := (pullCall rx 7 (pullFetch 0)).2.bank
    a.cells[0]?.any fun c =>
      let relabeled := setOwner a 0 { c with route := some 8 }
      !routeAttributed wrong && !valid wrong && !routeAttributed relabeled && !valid relabeled
end UPProtocol.Profile.Transport.ReturnBank.CIHeldP061

/-! #### P062 pins `Profile.Transport.ReturnBank.pullCall` d=0. Clusters: HOLD-FQ-07. Source
`UPProtocol/Thm/Profile/Transport/ReturnBank.lean:3459` (verbatim). -/
namespace UPProtocol.Profile.Transport.ReturnBank.CIHeldP062
open UPProtocol.Transport
open UPProtocol.Transport.Iceoryx2
open UPProtocol.Profile.Transport.Iceoryx2
private def pullRoute : Route :=
  { number := 7, source := ⟨"device1", 0x3BA, 1, 3, 0x9876⟩, storage := .zeroCopy,
    maxBytes := 2, depth := 2, slots := 3, alignment := 1 }
private def pullLimits : Limits := { metadata := 1, payload := 2, alignment := 1 }
private def refusedFrame : Frame := ⟨8, header .littleEndian ⟨0, 0, 0, 1⟩, 64, [0]⟩
private def admittedFrame : Frame := ⟨8, header .littleEndian ⟨1, 1, 1, 1⟩, 64, [1, 8]⟩
private def pullDecode : Bytes → Option Metadata.Decoded := fun _ =>
  let m : Message :=
    { id := ⟨0x03E87000, 0x8000000000000001⟩, source := ⟨"device1", 0x3BA, 1, 3, 0x9876⟩,
      kind := .publish, encoding := some 0 }
  some { attributes := m, present := some true }
private def pullFetch (refusals : Nat) : Nat → Frame :=
  fun id => if id < refusals then refusedFrame else admittedFrame
private def setup (h active : Nat) (budgets : List (Nat × Nat)) : EndpointProvision :=
  { activeEndpoints := active, extraEndpoints := 2 * h, routeBudgets := budgets,
    aggregateH := h, bounds := ⟨2, 3, 3⟩, subStorage := 100, retStorage := 100 }
private def arrival (j : Nat := 0) (r : Nat := 7) : Event :=
  { actor := .transport, action := .arrive, endpoint := ⟨j, 0⟩, route := some r }
private def errorIs (k : UCode) : Except UCode (Option Message) → Bool
  | .error code => code == k
  | _ => false
private def queuedIds (b : Bank) (i : Nat := 0) : List Nat :=
  (b.endpoints[i]?.map (fun e => e.incoming.map Prod.fst)).getD []
private def ledger (b : Bank) :=
  (b.capacity, b.slots, b.activeLimit, b.extraLimit, b.routeBudgets, b.bounds, b.reserved,
    b.refusals, b.cells, b.endpoints, b.next, b.debits, b.arrivals, b.origins, b.archived,
    b.repayments)
#guard (Routes.admitProfileRoute .sendOnly pullRoute { storage := .zeroCopy }).any fun ph =>
  (BoundChannel.bind ph pullLimits pullDecode).toOption.any fun ch =>
    (provisionPull (setup 1 1 [(7, 1)]) [⟨ch, 2⟩]).toOption.any fun start =>
      let rx := start.step (arrival 0)
      let (o, q) := pullCall rx 7 (pullFetch 0)
      errorIs .failedPrecondition o && ledger rx.bank == ledger q.bank &&
        ledger rx.bank == ledger start.bank && queuedIds q.bank 0 == [] &&
        !leaseValid rx.bank 0 ⟨0, 0⟩
end UPProtocol.Profile.Transport.ReturnBank.CIHeldP062

/-! #### P063 pins `Safety.establishedFor` d=1; `Safety.projectField` d=2;
`Safety.projectScopeFields` d=1; `Safety.resolveDecl` d=1. Clusters: HOLD-RT2-Q279. Source
`UPProtocol/Thm/Safety/Startup.lean:2041` (verbatim). -/
namespace UPProtocol.Safety.Regression.CIHeldP063
private def timing : Timing :=
  { clock := ⟨1, 65535⟩, binding := .pull true, deadline := 1024, latency := 24,
    resolution := 2, publication := some 10 }
private def qos : QoS :=
  { depth := 1, priority := .cs4, reliable := true, dropOldest := false, timing := some timing }
private def parts : List Source := [.package 7 2, .part 8 3]
private def route : Route :=
  { routeId := 12, key := 19, requested := qos, offered := qos, finite := some (.response 182),
    endingSources := ⟨some (some (.declared 1)), none⟩, endingContext := some (1, .eligible),
    responseBound := some 182, assurance := some .asilB, assessed := some .asilB,
    budget := some 1134, sources := parts, fact := none, contexts := [6],
    timingSupport := { phases := .given [1], reset := .given (.scope 3),
                       faults := .given [5, 7], configuration := .given (.package 7 2),
                       record := .given (.part 8 3, .established) },
    assuranceSupport := { configuration := .given (.package 7 2),
                          record := .given (.package 7 2, .established) } }
private def compat : CompatRecord :=
  { package := .package 7 2, releaser := .supported, components := [.part 8 3], contexts := [6] }
private def evidence : Evidence :=
  { declared := parts, graph := some parts, members := some parts, asil := true,
    packages := [{ id := 7, revision := 2, authority := some .supported }],
    level := some .b, compatibility := [.package 7 2], compatRecords := [compat],
    certificates := [⟨12, .timing (.response 182), route.timingSupport, [6, 7]⟩,
      ⟨12, .assurance .asilB, route.assuranceSupport, [6, 7]⟩] }
private def setup : Setup :=
  { mode := .locked, routes := [route], evidence, capacity := 4096, provider := 4,
    reachability := [⟨.route 12, .release, 77, [1], [1, 2]⟩],
    operations := [1, 2].map (fun op =>
      ⟨.package 7 2, .supported, .part 8 3, .route 12, .release, 77, op⟩),
    contract := .package 7 2, utcNs := some 0, releaseDay := 0, check := ⟨4, .package 7 2, true⟩,
    placed := true }
private def enters (s : Setup) : Bool := (prepare s).errors.isEmpty
private def release : GuaranteeDecl :=
  { scope := .route 12, guarantee := .release, kind := some .routeScoped, message := some 77,
    required := true,
    state := .established, configuration := some (.package 7 2), evidence := some (.part 8 3),
    covered := some [1], closure := some [1, 2], contexts := some [6], phases := some [1],
    domain := some .notApplicable, causes := some .notApplicable }
private def guarded (ds : List GuaranteeDecl) : Setup := { setup with guarantees := ds }
private def releaseRow (s : Setup) : GuaranteeRow := guaranteeRow s (.route 12) .release
#guard enters (guarded [release]) && (releaseRow (guarded [release])).admitted
end UPProtocol.Safety.Regression.CIHeldP063

/-! #### P064 pins `Safety.guaranteeErrors` d=0. Clusters: HOLD-RT2-Q278. Source
`UPProtocol/Thm/Safety/Startup.lean:2069` (verbatim). -/
namespace UPProtocol.Safety.Regression.CIHeldP064
private def timing : Timing :=
  { clock := ⟨1, 65535⟩, binding := .pull true, deadline := 1024, latency := 24,
    resolution := 2, publication := some 10 }
private def qos : QoS :=
  { depth := 1, priority := .cs4, reliable := true, dropOldest := false, timing := some timing }
private def parts : List Source := [.package 7 2, .part 8 3]
private def route : Route :=
  { routeId := 12, key := 19, requested := qos, offered := qos, finite := some (.response 182),
    endingSources := ⟨some (some (.declared 1)), none⟩, endingContext := some (1, .eligible),
    responseBound := some 182, assurance := some .asilB, assessed := some .asilB,
    budget := some 1134, sources := parts, fact := none, contexts := [6],
    timingSupport := { phases := .given [1], reset := .given (.scope 3),
                       faults := .given [5, 7], configuration := .given (.package 7 2),
                       record := .given (.part 8 3, .established) },
    assuranceSupport := { configuration := .given (.package 7 2),
                          record := .given (.package 7 2, .established) } }
private def compat : CompatRecord :=
  { package := .package 7 2, releaser := .supported, components := [.part 8 3], contexts := [6] }
private def evidence : Evidence :=
  { declared := parts, graph := some parts, members := some parts, asil := true,
    packages := [{ id := 7, revision := 2, authority := some .supported }],
    level := some .b, compatibility := [.package 7 2], compatRecords := [compat],
    certificates := [⟨12, .timing (.response 182), route.timingSupport, [6, 7]⟩,
      ⟨12, .assurance .asilB, route.assuranceSupport, [6, 7]⟩] }
private def setup : Setup :=
  { mode := .locked, routes := [route], evidence, capacity := 4096, provider := 4,
    reachability := [⟨.route 12, .release, 77, [1], [1, 2]⟩],
    operations := [1, 2].map (fun op =>
      ⟨.package 7 2, .supported, .part 8 3, .route 12, .release, 77, op⟩),
    contract := .package 7 2, utcNs := some 0, releaseDay := 0, check := ⟨4, .package 7 2, true⟩,
    placed := true }
private def gaps (s : Setup) : List (Subject × Cause) := guaranteeErrors s
#guard gaps { setup with requires := [(.route 12, .release)] } =
  [(.route 12, .guarantee (.route 12) .release .omitted)]
end UPProtocol.Safety.Regression.CIHeldP064

/-! #### P065 pins `Safety.establishedFor` d=1; `Safety.projectField` d=2;
`Safety.projectScopeFields` d=1; `Safety.resolveDecl` d=1. Clusters: HOLD-RT2-Q279. Source
`UPProtocol/Thm/Safety/Startup.lean:2084` (verbatim). -/
namespace UPProtocol.Safety.Regression.CIHeldP065
private def timing : Timing :=
  { clock := ⟨1, 65535⟩, binding := .pull true, deadline := 1024, latency := 24,
    resolution := 2, publication := some 10 }
private def qos : QoS :=
  { depth := 1, priority := .cs4, reliable := true, dropOldest := false, timing := some timing }
private def parts : List Source := [.package 7 2, .part 8 3]
private def route : Route :=
  { routeId := 12, key := 19, requested := qos, offered := qos, finite := some (.response 182),
    endingSources := ⟨some (some (.declared 1)), none⟩, endingContext := some (1, .eligible),
    responseBound := some 182, assurance := some .asilB, assessed := some .asilB,
    budget := some 1134, sources := parts, fact := none, contexts := [6],
    timingSupport := { phases := .given [1], reset := .given (.scope 3),
                       faults := .given [5, 7], configuration := .given (.package 7 2),
                       record := .given (.part 8 3, .established) },
    assuranceSupport := { configuration := .given (.package 7 2),
                          record := .given (.package 7 2, .established) } }
private def compat : CompatRecord :=
  { package := .package 7 2, releaser := .supported, components := [.part 8 3], contexts := [6] }
private def evidence : Evidence :=
  { declared := parts, graph := some parts, members := some parts, asil := true,
    packages := [{ id := 7, revision := 2, authority := some .supported }],
    level := some .b, compatibility := [.package 7 2], compatRecords := [compat],
    certificates := [⟨12, .timing (.response 182), route.timingSupport, [6, 7]⟩,
      ⟨12, .assurance .asilB, route.assuranceSupport, [6, 7]⟩] }
private def setup : Setup :=
  { mode := .locked, routes := [route], evidence, capacity := 4096, provider := 4,
    reachability := [⟨.route 12, .release, 77, [1], [1, 2]⟩],
    operations := [1, 2].map (fun op =>
      ⟨.package 7 2, .supported, .part 8 3, .route 12, .release, 77, op⟩),
    contract := .package 7 2, utcNs := some 0, releaseDay := 0, check := ⟨4, .package 7 2, true⟩,
    placed := true }
private def releaseRow (s : Setup) : GuaranteeRow := guaranteeRow s (.route 12) .release
private def triple (s : Setup) : Bool × Bool × Bool :=
  let r := releaseRow s
  (r.required, r.established, r.admitted)
#guard triple setup = (false, false, false)
end UPProtocol.Safety.Regression.CIHeldP065

/-! #### P066 pins `Safety.guaranteeErrors` d=0. Clusters: HOLD-RT2-Q278. Source
`UPProtocol/Thm/Safety/Startup.lean:2227` (verbatim). -/
namespace UPProtocol.Safety.Regression.CIHeldP066
private def timing : Timing :=
  { clock := ⟨1, 65535⟩, binding := .pull true, deadline := 1024, latency := 24,
    resolution := 2, publication := some 10 }
private def qos : QoS :=
  { depth := 1, priority := .cs4, reliable := true, dropOldest := false, timing := some timing }
private def parts : List Source := [.package 7 2, .part 8 3]
private def route : Route :=
  { routeId := 12, key := 19, requested := qos, offered := qos, finite := some (.response 182),
    endingSources := ⟨some (some (.declared 1)), none⟩, endingContext := some (1, .eligible),
    responseBound := some 182, assurance := some .asilB, assessed := some .asilB,
    budget := some 1134, sources := parts, fact := none, contexts := [6],
    timingSupport := { phases := .given [1], reset := .given (.scope 3),
                       faults := .given [5, 7], configuration := .given (.package 7 2),
                       record := .given (.part 8 3, .established) },
    assuranceSupport := { configuration := .given (.package 7 2),
                          record := .given (.package 7 2, .established) } }
private def compat : CompatRecord :=
  { package := .package 7 2, releaser := .supported, components := [.part 8 3], contexts := [6] }
private def evidence : Evidence :=
  { declared := parts, graph := some parts, members := some parts, asil := true,
    packages := [{ id := 7, revision := 2, authority := some .supported }],
    level := some .b, compatibility := [.package 7 2], compatRecords := [compat],
    certificates := [⟨12, .timing (.response 182), route.timingSupport, [6, 7]⟩,
      ⟨12, .assurance .asilB, route.assuranceSupport, [6, 7]⟩] }
private def setup : Setup :=
  { mode := .locked, routes := [route], evidence, capacity := 4096, provider := 4,
    reachability := [⟨.route 12, .release, 77, [1], [1, 2]⟩],
    operations := [1, 2].map (fun op =>
      ⟨.package 7 2, .supported, .part 8 3, .route 12, .release, 77, op⟩),
    contract := .package 7 2, utcNs := some 0, releaseDay := 0, check := ⟨4, .package 7 2, true⟩,
    placed := true }
private def gaps (s : Setup) : List (Subject × Cause) := guaranteeErrors s
private def defaults : SharedDefaults := ⟨true, false, 0⟩
private def declared (key : Nat) (d : SharedDecl) : Route :=
  let q := d.resolve defaults qos
  { route with key, requested := q, offered := q }
#guard gaps { setup with requires := [(.helper 9, .release)] } =
  [(.setup, .guarantee (.helper 9) .release .unconfigured)]
end UPProtocol.Safety.Regression.CIHeldP066

/-! #### P067 pins `Safety.GroupCall.inventory` d=1; `Safety.attemptMember` d=3; `Safety.enterGroup`
d=0; `Safety.runMembers` d=1. Clusters: HOLD-RT2-Q262. Source
`UPProtocol/Thm/Safety/Startup.lean:2424` (verbatim). -/
namespace UPProtocol.Safety.Regression.CIHeldP067
private def timing : Timing :=
  { clock := ⟨1, 65535⟩, binding := .pull true, deadline := 1024, latency := 24,
    resolution := 2, publication := some 10 }
private def qos : QoS :=
  { depth := 1, priority := .cs4, reliable := true, dropOldest := false, timing := some timing }
private def parts : List Source := [.package 7 2, .part 8 3]
private def route : Route :=
  { routeId := 12, key := 19, requested := qos, offered := qos, finite := some (.response 182),
    endingSources := ⟨some (some (.declared 1)), none⟩, endingContext := some (1, .eligible),
    responseBound := some 182, assurance := some .asilB, assessed := some .asilB,
    budget := some 1134, sources := parts, fact := none, contexts := [6],
    timingSupport := { phases := .given [1], reset := .given (.scope 3),
                       faults := .given [5, 7], configuration := .given (.package 7 2),
                       record := .given (.part 8 3, .established) },
    assuranceSupport := { configuration := .given (.package 7 2),
                          record := .given (.package 7 2, .established) } }
private def compat : CompatRecord :=
  { package := .package 7 2, releaser := .supported, components := [.part 8 3], contexts := [6] }
private def evidence : Evidence :=
  { declared := parts, graph := some parts, members := some parts, asil := true,
    packages := [{ id := 7, revision := 2, authority := some .supported }],
    level := some .b, compatibility := [.package 7 2], compatRecords := [compat],
    certificates := [⟨12, .timing (.response 182), route.timingSupport, [6, 7]⟩,
      ⟨12, .assurance .asilB, route.assuranceSupport, [6, 7]⟩] }
private def setup : Setup :=
  { mode := .locked, routes := [route], evidence, capacity := 4096, provider := 4,
    reachability := [⟨.route 12, .release, 77, [1], [1, 2]⟩],
    operations := [1, 2].map (fun op =>
      ⟨.package 7 2, .supported, .part 8 3, .route 12, .release, 77, op⟩),
    contract := .package 7 2, utcNs := some 0, releaseDay := 0, check := ⟨4, .package 7 2, true⟩,
    placed := true }
private def defaults : SharedDefaults := ⟨true, false, 0⟩
private def declared (key : Nat) (d : SharedDecl) : Route :=
  let q := d.resolve defaults qos
  { route with key, requested := q, offered := q }
#guard
  let c := requiredCapacity setup
  let g : GroupCall := ⟨.locked, [⟨c + 2, 0, 0, setup⟩], List.range (c + 1),
    c, setup.repository, []⟩
  (enterGroup g).preflight == some .storage
end UPProtocol.Safety.Regression.CIHeldP067

/-! #### P068 pins `Safety.gapFor` d=0. Clusters: HOLD-RT2-Q278, HOLD-RT2-Q279. Source
`UPProtocol/Thm/Safety/Startup.lean:2554` (verbatim). -/
namespace UPProtocol.Safety.Regression.CIHeldP068
private def timing : Timing :=
  { clock := ⟨1, 65535⟩, binding := .pull true, deadline := 1024, latency := 24,
    resolution := 2, publication := some 10 }
private def qos : QoS :=
  { depth := 1, priority := .cs4, reliable := true, dropOldest := false, timing := some timing }
private def parts : List Source := [.package 7 2, .part 8 3]
private def route : Route :=
  { routeId := 12, key := 19, requested := qos, offered := qos, finite := some (.response 182),
    endingSources := ⟨some (some (.declared 1)), none⟩, endingContext := some (1, .eligible),
    responseBound := some 182, assurance := some .asilB, assessed := some .asilB,
    budget := some 1134, sources := parts, fact := none, contexts := [6],
    timingSupport := { phases := .given [1], reset := .given (.scope 3),
                       faults := .given [5, 7], configuration := .given (.package 7 2),
                       record := .given (.part 8 3, .established) },
    assuranceSupport := { configuration := .given (.package 7 2),
                          record := .given (.package 7 2, .established) } }
private def compat : CompatRecord :=
  { package := .package 7 2, releaser := .supported, components := [.part 8 3], contexts := [6] }
private def evidence : Evidence :=
  { declared := parts, graph := some parts, members := some parts, asil := true,
    packages := [{ id := 7, revision := 2, authority := some .supported }],
    level := some .b, compatibility := [.package 7 2], compatRecords := [compat],
    certificates := [⟨12, .timing (.response 182), route.timingSupport, [6, 7]⟩,
      ⟨12, .assurance .asilB, route.assuranceSupport, [6, 7]⟩] }
private def setup : Setup :=
  { mode := .locked, routes := [route], evidence, capacity := 4096, provider := 4,
    reachability := [⟨.route 12, .release, 77, [1], [1, 2]⟩],
    operations := [1, 2].map (fun op =>
      ⟨.package 7 2, .supported, .part 8 3, .route 12, .release, 77, op⟩),
    contract := .package 7 2, utcNs := some 0, releaseDay := 0, check := ⟨4, .package 7 2, true⟩,
    placed := true }
private def modes : List Mode := [.off, .report, .enforce, .locked]
private def enters (s : Setup) : Bool := (prepare s).errors.isEmpty
private def release : GuaranteeDecl :=
  { scope := .route 12, guarantee := .release, kind := some .routeScoped, message := some 77,
    required := true,
    state := .established, configuration := some (.package 7 2), evidence := some (.part 8 3),
    covered := some [1], closure := some [1, 2], contexts := some [6], phases := some [1],
    domain := some .notApplicable, causes := some .notApplicable }
private def guarded (ds : List GuaranteeDecl) : Setup := { setup with guarantees := ds }
private def releaseRow (s : Setup) : GuaranteeRow := guaranteeRow s (.route 12) .release
private def defaults : SharedDefaults := ⟨true, false, 0⟩
private def declared (key : Nat) (d : SharedDecl) : Route :=
  let q := d.resolve defaults qos
  { route with key, requested := q, offered := q }
#guard modes.all fun m =>
  let s := { guarded [release] with mode := m, evidence.members := some [.package 7 2] }
  !(releaseRow s).established && !enters s &&
    gapFor s (.route 12) .release == some (.component (.part 8 3))
end UPProtocol.Safety.Regression.CIHeldP068

/-! #### P069 pins `Safety.establishedIn` d=0; `Safety.evidenceGap` d=1. Clusters: HOLD-RT2-Q278.
Source `UPProtocol/Thm/Safety/Startup.lean:2558` (verbatim). -/
namespace UPProtocol.Safety.Regression.CIHeldP069
private def timing : Timing :=
  { clock := ⟨1, 65535⟩, binding := .pull true, deadline := 1024, latency := 24,
    resolution := 2, publication := some 10 }
private def qos : QoS :=
  { depth := 1, priority := .cs4, reliable := true, dropOldest := false, timing := some timing }
private def parts : List Source := [.package 7 2, .part 8 3]
private def route : Route :=
  { routeId := 12, key := 19, requested := qos, offered := qos, finite := some (.response 182),
    endingSources := ⟨some (some (.declared 1)), none⟩, endingContext := some (1, .eligible),
    responseBound := some 182, assurance := some .asilB, assessed := some .asilB,
    budget := some 1134, sources := parts, fact := none, contexts := [6],
    timingSupport := { phases := .given [1], reset := .given (.scope 3),
                       faults := .given [5, 7], configuration := .given (.package 7 2),
                       record := .given (.part 8 3, .established) },
    assuranceSupport := { configuration := .given (.package 7 2),
                          record := .given (.package 7 2, .established) } }
private def compat : CompatRecord :=
  { package := .package 7 2, releaser := .supported, components := [.part 8 3], contexts := [6] }
private def evidence : Evidence :=
  { declared := parts, graph := some parts, members := some parts, asil := true,
    packages := [{ id := 7, revision := 2, authority := some .supported }],
    level := some .b, compatibility := [.package 7 2], compatRecords := [compat],
    certificates := [⟨12, .timing (.response 182), route.timingSupport, [6, 7]⟩,
      ⟨12, .assurance .asilB, route.assuranceSupport, [6, 7]⟩] }
private def setup : Setup :=
  { mode := .locked, routes := [route], evidence, capacity := 4096, provider := 4,
    reachability := [⟨.route 12, .release, 77, [1], [1, 2]⟩],
    operations := [1, 2].map (fun op =>
      ⟨.package 7 2, .supported, .part 8 3, .route 12, .release, 77, op⟩),
    contract := .package 7 2, utcNs := some 0, releaseDay := 0, check := ⟨4, .package 7 2, true⟩,
    placed := true }
private def release : GuaranteeDecl :=
  { scope := .route 12, guarantee := .release, kind := some .routeScoped, message := some 77,
    required := true,
    state := .established, configuration := some (.package 7 2), evidence := some (.part 8 3),
    covered := some [1], closure := some [1, 2], contexts := some [6], phases := some [1],
    domain := some .notApplicable, causes := some .notApplicable }
private def defaults : SharedDefaults := ⟨true, false, 0⟩
private def declared (key : Nat) (d : SharedDecl) : Route :=
  let q := d.resolve defaults qos
  { route with key, requested := q, offered := q }
#guard !establishedIn setup { release with message := some 78 }
end UPProtocol.Safety.Regression.CIHeldP069

/-! #### P070 pins `Safety.establishedIn` d=0; `Safety.evidenceGap` d=1. Clusters: HOLD-RT2-Q278.
Source `UPProtocol/Thm/Safety/Startup.lean:2562` (verbatim). -/
namespace UPProtocol.Safety.Regression.CIHeldP070
private def timing : Timing :=
  { clock := ⟨1, 65535⟩, binding := .pull true, deadline := 1024, latency := 24,
    resolution := 2, publication := some 10 }
private def qos : QoS :=
  { depth := 1, priority := .cs4, reliable := true, dropOldest := false, timing := some timing }
private def parts : List Source := [.package 7 2, .part 8 3]
private def route : Route :=
  { routeId := 12, key := 19, requested := qos, offered := qos, finite := some (.response 182),
    endingSources := ⟨some (some (.declared 1)), none⟩, endingContext := some (1, .eligible),
    responseBound := some 182, assurance := some .asilB, assessed := some .asilB,
    budget := some 1134, sources := parts, fact := none, contexts := [6],
    timingSupport := { phases := .given [1], reset := .given (.scope 3),
                       faults := .given [5, 7], configuration := .given (.package 7 2),
                       record := .given (.part 8 3, .established) },
    assuranceSupport := { configuration := .given (.package 7 2),
                          record := .given (.package 7 2, .established) } }
private def compat : CompatRecord :=
  { package := .package 7 2, releaser := .supported, components := [.part 8 3], contexts := [6] }
private def evidence : Evidence :=
  { declared := parts, graph := some parts, members := some parts, asil := true,
    packages := [{ id := 7, revision := 2, authority := some .supported }],
    level := some .b, compatibility := [.package 7 2], compatRecords := [compat],
    certificates := [⟨12, .timing (.response 182), route.timingSupport, [6, 7]⟩,
      ⟨12, .assurance .asilB, route.assuranceSupport, [6, 7]⟩] }
private def setup : Setup :=
  { mode := .locked, routes := [route], evidence, capacity := 4096, provider := 4,
    reachability := [⟨.route 12, .release, 77, [1], [1, 2]⟩],
    operations := [1, 2].map (fun op =>
      ⟨.package 7 2, .supported, .part 8 3, .route 12, .release, 77, op⟩),
    contract := .package 7 2, utcNs := some 0, releaseDay := 0, check := ⟨4, .package 7 2, true⟩,
    placed := true }
private def release : GuaranteeDecl :=
  { scope := .route 12, guarantee := .release, kind := some .routeScoped, message := some 77,
    required := true,
    state := .established, configuration := some (.package 7 2), evidence := some (.part 8 3),
    covered := some [1], closure := some [1, 2], contexts := some [6], phases := some [1],
    domain := some .notApplicable, causes := some .notApplicable }
private def defaults : SharedDefaults := ⟨true, false, 0⟩
private def declared (key : Nat) (d : SharedDecl) : Route :=
  let q := d.resolve defaults qos
  { route with key, requested := q, offered := q }
#guard !establishedIn { setup with operations := setup.operations.take 1 } release
end UPProtocol.Safety.Regression.CIHeldP070

/-! #### P071 pins `Safety.gapFor` d=0. Clusters: HOLD-RT2-Q278, HOLD-RT2-Q279. Source
`UPProtocol/Thm/Safety/Startup.lean:2563` (verbatim). -/
namespace UPProtocol.Safety.Regression.CIHeldP071
private def timing : Timing :=
  { clock := ⟨1, 65535⟩, binding := .pull true, deadline := 1024, latency := 24,
    resolution := 2, publication := some 10 }
private def qos : QoS :=
  { depth := 1, priority := .cs4, reliable := true, dropOldest := false, timing := some timing }
private def parts : List Source := [.package 7 2, .part 8 3]
private def route : Route :=
  { routeId := 12, key := 19, requested := qos, offered := qos, finite := some (.response 182),
    endingSources := ⟨some (some (.declared 1)), none⟩, endingContext := some (1, .eligible),
    responseBound := some 182, assurance := some .asilB, assessed := some .asilB,
    budget := some 1134, sources := parts, fact := none, contexts := [6],
    timingSupport := { phases := .given [1], reset := .given (.scope 3),
                       faults := .given [5, 7], configuration := .given (.package 7 2),
                       record := .given (.part 8 3, .established) },
    assuranceSupport := { configuration := .given (.package 7 2),
                          record := .given (.package 7 2, .established) } }
private def compat : CompatRecord :=
  { package := .package 7 2, releaser := .supported, components := [.part 8 3], contexts := [6] }
private def evidence : Evidence :=
  { declared := parts, graph := some parts, members := some parts, asil := true,
    packages := [{ id := 7, revision := 2, authority := some .supported }],
    level := some .b, compatibility := [.package 7 2], compatRecords := [compat],
    certificates := [⟨12, .timing (.response 182), route.timingSupport, [6, 7]⟩,
      ⟨12, .assurance .asilB, route.assuranceSupport, [6, 7]⟩] }
private def setup : Setup :=
  { mode := .locked, routes := [route], evidence, capacity := 4096, provider := 4,
    reachability := [⟨.route 12, .release, 77, [1], [1, 2]⟩],
    operations := [1, 2].map (fun op =>
      ⟨.package 7 2, .supported, .part 8 3, .route 12, .release, 77, op⟩),
    contract := .package 7 2, utcNs := some 0, releaseDay := 0, check := ⟨4, .package 7 2, true⟩,
    placed := true }
private def release : GuaranteeDecl :=
  { scope := .route 12, guarantee := .release, kind := some .routeScoped, message := some 77,
    required := true,
    state := .established, configuration := some (.package 7 2), evidence := some (.part 8 3),
    covered := some [1], closure := some [1, 2], contexts := some [6], phases := some [1],
    domain := some .notApplicable, causes := some .notApplicable }
private def guarded (ds : List GuaranteeDecl) : Setup := { setup with guarantees := ds }
private def releaseRow (s : Setup) : GuaranteeRow := guaranteeRow s (.route 12) .release
private def defaults : SharedDefaults := ⟨true, false, 0⟩
private def declared (key : Nat) (d : SharedDecl) : Route :=
  let q := d.resolve defaults qos
  { route with key, requested := q, offered := q }
#guard
  let absent := { release with kind := none }
  let s := guarded [absent]
  let fields := (releaseRow s).fields
  fields.kind == .missing && fields.covered == .verbatim [1] &&
    fields.closure == .verbatim [1, 2] && !establishedIn s absent &&
    gapFor s (.route 12) .release == some .missingField &&
    (releaseRow (guarded [release, absent])).fields.kind == .ambiguous &&
    (releaseRow (guarded [absent, release])).fields.kind == .ambiguous
end UPProtocol.Safety.Regression.CIHeldP071

/-! #### P072 pins `Safety.buildFindings` d=1. Clusters: (governed only). Source
`UPProtocol/Thm/Safety/Startup.lean:2611` (verbatim). -/
namespace UPProtocol.Safety.Regression.CIHeldP072
private def timing : Timing :=
  { clock := ⟨1, 65535⟩, binding := .pull true, deadline := 1024, latency := 24,
    resolution := 2, publication := some 10 }
private def qos : QoS :=
  { depth := 1, priority := .cs4, reliable := true, dropOldest := false, timing := some timing }
private def parts : List Source := [.package 7 2, .part 8 3]
private def route : Route :=
  { routeId := 12, key := 19, requested := qos, offered := qos, finite := some (.response 182),
    endingSources := ⟨some (some (.declared 1)), none⟩, endingContext := some (1, .eligible),
    responseBound := some 182, assurance := some .asilB, assessed := some .asilB,
    budget := some 1134, sources := parts, fact := none, contexts := [6],
    timingSupport := { phases := .given [1], reset := .given (.scope 3),
                       faults := .given [5, 7], configuration := .given (.package 7 2),
                       record := .given (.part 8 3, .established) },
    assuranceSupport := { configuration := .given (.package 7 2),
                          record := .given (.package 7 2, .established) } }
private def compat : CompatRecord :=
  { package := .package 7 2, releaser := .supported, components := [.part 8 3], contexts := [6] }
private def evidence : Evidence :=
  { declared := parts, graph := some parts, members := some parts, asil := true,
    packages := [{ id := 7, revision := 2, authority := some .supported }],
    level := some .b, compatibility := [.package 7 2], compatRecords := [compat],
    certificates := [⟨12, .timing (.response 182), route.timingSupport, [6, 7]⟩,
      ⟨12, .assurance .asilB, route.assuranceSupport, [6, 7]⟩] }
private def setup : Setup :=
  { mode := .locked, routes := [route], evidence, capacity := 4096, provider := 4,
    reachability := [⟨.route 12, .release, 77, [1], [1, 2]⟩],
    operations := [1, 2].map (fun op =>
      ⟨.package 7 2, .supported, .part 8 3, .route 12, .release, 77, op⟩),
    contract := .package 7 2, utcNs := some 0, releaseDay := 0, check := ⟨4, .package 7 2, true⟩,
    placed := true }
private def detector (key : Nat) (evt : Bool) : Route :=
  let q := { qos with timing := none, eventOnly := evt }
  { route with key, requested := q, offered := q, finite := none, detector := true }
private def defaults : SharedDefaults := ⟨true, false, 0⟩
private def declared (key : Nat) (d : SharedDecl) : Route :=
  let q := d.resolve defaults qos
  { route with key, requested := q, offered := q }
private def neitherEndpoint : Route :=
  let q := { qos with timing := none, eventOnly := false }
  { route with key := 22, requested := q, offered := q, finite := none, detector := false }
#guard
  let s := { setup with routes := [neitherEndpoint, { route with detector := true }] }
  (allFindings s).isEmpty && detectorRefusals s.routes == [(.route 12, .detectorDeadline [] [22])]
end UPProtocol.Safety.Regression.CIHeldP072

/-! #### P073 pins `Safety.buildFindings` d=1. Clusters: (governed only). Source
`UPProtocol/Thm/Safety/Startup.lean:2636` (verbatim). -/
namespace UPProtocol.Safety.Regression.CIHeldP073
private def timing : Timing :=
  { clock := ⟨1, 65535⟩, binding := .pull true, deadline := 1024, latency := 24,
    resolution := 2, publication := some 10 }
private def qos : QoS :=
  { depth := 1, priority := .cs4, reliable := true, dropOldest := false, timing := some timing }
private def parts : List Source := [.package 7 2, .part 8 3]
private def route : Route :=
  { routeId := 12, key := 19, requested := qos, offered := qos, finite := some (.response 182),
    endingSources := ⟨some (some (.declared 1)), none⟩, endingContext := some (1, .eligible),
    responseBound := some 182, assurance := some .asilB, assessed := some .asilB,
    budget := some 1134, sources := parts, fact := none, contexts := [6],
    timingSupport := { phases := .given [1], reset := .given (.scope 3),
                       faults := .given [5, 7], configuration := .given (.package 7 2),
                       record := .given (.part 8 3, .established) },
    assuranceSupport := { configuration := .given (.package 7 2),
                          record := .given (.package 7 2, .established) } }
private def compat : CompatRecord :=
  { package := .package 7 2, releaser := .supported, components := [.part 8 3], contexts := [6] }
private def evidence : Evidence :=
  { declared := parts, graph := some parts, members := some parts, asil := true,
    packages := [{ id := 7, revision := 2, authority := some .supported }],
    level := some .b, compatibility := [.package 7 2], compatRecords := [compat],
    certificates := [⟨12, .timing (.response 182), route.timingSupport, [6, 7]⟩,
      ⟨12, .assurance .asilB, route.assuranceSupport, [6, 7]⟩] }
private def setup : Setup :=
  { mode := .locked, routes := [route], evidence, capacity := 4096, provider := 4,
    reachability := [⟨.route 12, .release, 77, [1], [1, 2]⟩],
    operations := [1, 2].map (fun op =>
      ⟨.package 7 2, .supported, .part 8 3, .route 12, .release, 77, op⟩),
    contract := .package 7 2, utcNs := some 0, releaseDay := 0, check := ⟨4, .package 7 2, true⟩,
    placed := true }
private def defaults : SharedDefaults := ⟨true, false, 0⟩
private def declared (key : Nat) (d : SharedDecl) : Route :=
  let q := d.resolve defaults qos
  { route with key, requested := q, offered := q }
#guard
  let warn := fun t => (allFindings { setup with utcNs := t, releaseDay := 1 }).map Finding.rule
  warn none == [] && warn (some 86399999999999) == ["req~ssr-strict-report-warning-early-clock~2"]
    && warn (some 86400000000000) == [] && warn (some 86400000000001) == []
end UPProtocol.Safety.Regression.CIHeldP073

/-! #### P074 pins `Safety.statusAt` d=0. Clusters: HOLD-POL-05. Source
`UPProtocol/Thm/Safety/Startup.lean:2640` (verbatim). -/
namespace UPProtocol.Safety.Regression.CIHeldP074
private def timing : Timing :=
  { clock := ⟨1, 65535⟩, binding := .pull true, deadline := 1024, latency := 24,
    resolution := 2, publication := some 10 }
private def qos : QoS :=
  { depth := 1, priority := .cs4, reliable := true, dropOldest := false, timing := some timing }
private def parts : List Source := [.package 7 2, .part 8 3]
private def route : Route :=
  { routeId := 12, key := 19, requested := qos, offered := qos, finite := some (.response 182),
    endingSources := ⟨some (some (.declared 1)), none⟩, endingContext := some (1, .eligible),
    responseBound := some 182, assurance := some .asilB, assessed := some .asilB,
    budget := some 1134, sources := parts, fact := none, contexts := [6],
    timingSupport := { phases := .given [1], reset := .given (.scope 3),
                       faults := .given [5, 7], configuration := .given (.package 7 2),
                       record := .given (.part 8 3, .established) },
    assuranceSupport := { configuration := .given (.package 7 2),
                          record := .given (.package 7 2, .established) } }
private def compat : CompatRecord :=
  { package := .package 7 2, releaser := .supported, components := [.part 8 3], contexts := [6] }
private def evidence : Evidence :=
  { declared := parts, graph := some parts, members := some parts, asil := true,
    packages := [{ id := 7, revision := 2, authority := some .supported }],
    level := some .b, compatibility := [.package 7 2], compatRecords := [compat],
    certificates := [⟨12, .timing (.response 182), route.timingSupport, [6, 7]⟩,
      ⟨12, .assurance .asilB, route.assuranceSupport, [6, 7]⟩] }
private def setup : Setup :=
  { mode := .locked, routes := [route], evidence, capacity := 4096, provider := 4,
    reachability := [⟨.route 12, .release, 77, [1], [1, 2]⟩],
    operations := [1, 2].map (fun op =>
      ⟨.package 7 2, .supported, .part 8 3, .route 12, .release, 77, op⟩),
    contract := .package 7 2, utcNs := some 0, releaseDay := 0, check := ⟨4, .package 7 2, true⟩,
    placed := true }
private def defaults : SharedDefaults := ⟨true, false, 0⟩
private def declared (key : Nat) (d : SharedDecl) : Route :=
  let q := d.resolve defaults qos
  { route with key, requested := q, offered := q }
#guard
  let sid := "req~ssr-strict-report-warning-no-restart-path~1"
  let s := { setup with
    repository := "R2", evidence.restartMissing := true, adopted := [sid]
    statuses := [⟨"R1", sid, 1, some "Adopted"⟩] }
  statusAt "R2" [⟨"R2", sid, 2, some "Adopted"⟩] sid == ⟨"R2", sid, 1, some "Draft"⟩ &&
  (reportFor s).items.contains ⟨"R2", sid, 1, some "Draft"⟩ &&
    (reportFor { s with repository := "R1", adopted := [] }).items.contains
      ⟨"R1", sid, 1, some "Adopted"⟩
end UPProtocol.Safety.Regression.CIHeldP074

/-! #### P075 pins `Safety.GroupCall.inventory` d=1; `Safety.attemptMember` d=3; `Safety.enterGroup`
d=0; `Safety.runMembers` d=1; `Safety.statusAt` d=2. Clusters: HOLD-POL-05, HOLD-RT2-Q262.
Source `UPProtocol/Thm/Safety/Startup.lean:2685` (verbatim). -/
namespace UPProtocol.Safety.Regression.CIHeldP075
#guard
  let adopted : ItemStatus := ⟨"R", survivorFinding.rule, 3, some "Adopted"⟩
  let g : GroupCall := ⟨.locked, [], [42], 0, "R", [adopted]⟩
  let c := requiredGroupCapacity g
  (enterGroup { g with capacity := c - 1 }).preflight == some .storage &&
    (enterGroup { g with capacity := c }).report.any fun rep =>
      rep.duties == basicDuties && rep.items.contains adopted && groupRows rep == c
end UPProtocol.Safety.Regression.CIHeldP075

/-! #### P076 pins `Transport.SomeIp.judge` d=1. Clusters: HOLD-R2-TRN-08H. Source
`UPProtocol/Thm/Transport/SomeIp.lean:1253` (verbatim). -/
namespace UPProtocol.Transport.SomeIp.CIHeldP076
private def udpStock : Wire :=
  { service := 3, resource := 7, client := 17, session := 1, major := 1, kind := 0 }
private def udpActive : Cache :=
  activate (reserve method {} (runtime 1000) udpStock .accepted) 0
#guard ((byTenure udpActive 0).bind (·.draft.connection)) == none
end UPProtocol.Transport.SomeIp.CIHeldP076

/-! #### P077 pins `Transport.SomeIp.reversePreflight` d=1. Clusters: HOLD-SC-04. Source
`UPProtocol/Thm/Transport/SomeIp.lean:1261` (verbatim). -/
namespace UPProtocol.Transport.SomeIp.CIHeldP077
private def udpStock : Wire :=
  { service := 3, resource := 7, client := 17, session := 1, major := 1, kind := 0 }
private def udpActive : Cache :=
  activate (reserve method {} (runtime 1000) udpStock .accepted) 0
private def udpReq : Message :=
  ((byTenure udpActive 0).map (·.draft.request)).getD request
private def udpResp : Message :=
  reply udpReq ⟨0x44C7000, 0x8000000000000012⟩ .ok
#guard (reverseClaim method udpActive (runtime 1100) udpResp []).1.toOption.isSome
end UPProtocol.Transport.SomeIp.CIHeldP077

/-! #### P078 pins `Transport.SomeIp.reversePreflight` d=1. Clusters: HOLD-SC-04. Source
`UPProtocol/Thm/Transport/SomeIp.lean:1262` (verbatim). -/
namespace UPProtocol.Transport.SomeIp.CIHeldP078
private def udpStock : Wire :=
  { service := 3, resource := 7, client := 17, session := 1, major := 1, kind := 0 }
private def udpActive : Cache :=
  activate (reserve method {} (runtime 1000) udpStock .accepted) 0
private def udpReq : Message :=
  ((byTenure udpActive 0).map (·.draft.request)).getD request
private def udpResp : Message :=
  reply udpReq ⟨0x44C7000, 0x8000000000000012⟩ .ok
private def otherEp : Endpoint := ⟨"client", 30599⟩
#guard (reverseClaim method udpActive (runtime 1100) udpResp [otherEp]).1.toOption.isSome
end UPProtocol.Transport.SomeIp.CIHeldP078

/-! #### P079 pins `Transport.SomeIp.deliver` d=0. Clusters: HOLD-RT2-Q123. Source
`UPProtocol/Thm/Transport/SomeIp.lean:1673` (verbatim). -/
namespace UPProtocol.Transport.SomeIp.CIHeldP079
private def pubAddr : Uri := ⟨"service", 3, 1, 1, 0x8001⟩
private def pushPat : Classic.Pattern := { source := pubAddr }
private def pushReg : Classic.Registration := ⟨pushPat, 1⟩
private def pushBase : Service :=
  let c0 : Classic.Service := { config := { mapping := .zenoh, push := true } }
  { classic := (Classic.register c0 pushReg).2, mechanism := .push, bound := 4 }
private def invMsg (ttl : Option Nat) (nonce : UInt64) : Message :=
  { source := pubAddr, kind := .publish, priority := .cs1, ttl, id := ⟨0x3E87000, nonce⟩ }
private def owedTtl10 : Service := (deliver pushBase (invMsg (some 10) 0x8000000000000004) 1000).2
#guard (dispatchPush owedTtl10 1010).1.isSome
end UPProtocol.Transport.SomeIp.CIHeldP079

/-! #### P080 pins `Transport.SomeIp.deliver` d=0. Clusters: HOLD-RT2-Q123. Source
`UPProtocol/Thm/Transport/SomeIp.lean:1678` (verbatim). -/
namespace UPProtocol.Transport.SomeIp.CIHeldP080
private def pubAddr : Uri := ⟨"service", 3, 1, 1, 0x8001⟩
private def pushPat : Classic.Pattern := { source := pubAddr }
private def pushReg : Classic.Registration := ⟨pushPat, 1⟩
private def pushBase : Service :=
  let c0 : Classic.Service := { config := { mapping := .zenoh, push := true } }
  { classic := (Classic.register c0 pushReg).2, mechanism := .push, bound := 4 }
private def invMsg (ttl : Option Nat) (nonce : UInt64) : Message :=
  { source := pubAddr, kind := .publish, priority := .cs1, ttl, id := ⟨0x3E87000, nonce⟩ }
private def owedTtl0 : Service := (deliver pushBase (invMsg (some 0) 0x8000000000000005) 1000).2
#guard (dispatchPush owedTtl0 999999).1.isSome
end UPProtocol.Transport.SomeIp.CIHeldP080

/-! #### P081 pins `Wires.Native.borrow` d=0; `Wires.Native.copyTrace` d=1. Clusters:
HOLD-P1-W1B-COPYROUTE, HOLD-SC-01. Source `UPProtocol/Thm/Wires/Lease.lean:1322` (verbatim). -/
namespace UPProtocol.Wires.Native.CIHeldP081
open E2E
private def padSrc : RawSource := ⟨"pub.example", 1, 1, 1, 0x8001⟩
private def u16Ident : Identity := ⟨"U16", 2, 2, .field "val" 0 2 2 (.scalar .u16 1 2), "le", true⟩
private def u16Agr (p : Path) : Agreement :=
  ⟨"r", u16Ident, u16Ident, 0xf0e2, none, 1, ⟨some 0xf0e2, []⟩, p, none, none⟩
private def copyA : Agreement := u16Agr (.copy 1024 64 true true)
private def u16Frame (bs : Bytes) (gen : Nat := 7) (w : Option Writer := some ⟨u16Ident, 1, none⟩) :
    Frame :=
  ⟨⟨bs, padSrc, none, 0xf0e2, true⟩, 64, 64, w, gen, bs.length, true, .owned⟩
#guard (borrow .plain copyA (u16Frame [99]) .idle).loan.isNone
end UPProtocol.Wires.Native.CIHeldP081

/-! #### P082 pins `Wires.Native.borrow` d=0; `Wires.Native.copyTrace` d=1. Clusters:
HOLD-P1-W1B-COPYROUTE, HOLD-SC-01. Source `UPProtocol/Thm/Wires/Lease.lean:1323` (verbatim). -/
namespace UPProtocol.Wires.Native.CIHeldP082
open E2E
private def padSrc : RawSource := ⟨"pub.example", 1, 1, 1, 0x8001⟩
private def u16Ident : Identity := ⟨"U16", 2, 2, .field "val" 0 2 2 (.scalar .u16 1 2), "le", true⟩
private def u16Agr (p : Path) : Agreement :=
  ⟨"r", u16Ident, u16Ident, 0xf0e2, none, 1, ⟨some 0xf0e2, []⟩, p, none, none⟩
private def copyA : Agreement := u16Agr (.copy 1024 64 true true)
private def u16Frame (bs : Bytes) (gen : Nat := 7) (w : Option Writer := some ⟨u16Ident, 1, none⟩) :
    Frame :=
  ⟨⟨bs, padSrc, none, 0xf0e2, true⟩, 64, 64, w, gen, bs.length, true, .owned⟩
#guard (borrow .plain copyA (u16Frame [99]) .idle).copies == []
end UPProtocol.Wires.Native.CIHeldP082

/-! #### P083 pins `Wires.Rpc.Deployment.valid` d=0. Clusters: (governed only). Source
`UPProtocol/Thm/Wires/Rpc.lean:613` (verbatim). -/
namespace UPProtocol.Wires.Rpc.CIHeldP083
open E2E
open Replay
#guard Deployment.valid ⟨none, [(0xf006, ⟨0xf001, 3, 2, some ⟨0xf002, 2, 1⟩, none⟩)]⟩
end UPProtocol.Wires.Rpc.CIHeldP083

/-! #### P084 pins `Wires.Rpc.Deployment` d=0. Clusters: (governed only). Source
`UPProtocol/Thm/Wires/Rpc.lean:619` (verbatim). -/
namespace UPProtocol.Wires.Rpc.CIHeldP084
open E2E
open Replay
private def p12Registry : Deployment := ⟨some 0xf0e2, [(0xf006, ⟨0xf0e2, 3, 2, none, none⟩)]⟩
#guard !p12Registry.valid
end UPProtocol.Wires.Rpc.CIHeldP084

/-! #### P085 pins `Wires.Rpc.Deployment` d=0. Clusters: (governed only). Source
`UPProtocol/Thm/Wires/Rpc.lean:620` (verbatim). -/
namespace UPProtocol.Wires.Rpc.CIHeldP085
open E2E
open Replay
private def unrelatedRegistry : Deployment := ⟨some 0xf0e2, [(0xf006, ⟨0xf001, 3, 2, none, none⟩)]⟩
#guard unrelatedRegistry.valid
end UPProtocol.Wires.Rpc.CIHeldP085

/-! #### P086 pins `Wires.Rpc.Deployment.valid` d=0. Clusters: (governed only). Source
`UPProtocol/Thm/Wires/Rpc.lean:622` (verbatim). -/
namespace UPProtocol.Wires.Rpc.CIHeldP086
open E2E
open Replay
#guard !(Deployment.valid ⟨some 0xf0e2,
  [(0xf006, ⟨0xf001, 3, 2, some ⟨0xf0e2, 2, 1⟩, none⟩)]⟩)
end UPProtocol.Wires.Rpc.CIHeldP086

/-! #### P087 pins `Wires.Rpc.privateGrammarsConsistent` d=1. Clusters: HOLD-P1-W1B-INNERNATIVE,
HOLD-R2-SAF-02. Source `UPProtocol/Thm/Wires/Serialized.lean:853` (verbatim). -/
namespace UPProtocol.Wires.Serialized.CIHeldP087
open E2E
open Replay
#guard xcdrIdentifierValid ⟨none, []⟩ [⟨0xf004, 3, 2⟩] 0xf004 2
end UPProtocol.Wires.Serialized.CIHeldP087

/-! #### P088 pins `Wires.Rpc.privateGrammarsConsistent` d=1. Clusters: HOLD-P1-W1B-INNERNATIVE,
HOLD-R2-SAF-02. Source `UPProtocol/Thm/Wires/Serialized.lean:854` (verbatim). -/
namespace UPProtocol.Wires.Serialized.CIHeldP088
open E2E
open Replay
#guard !xcdrIdentifierValid ⟨none, []⟩ [⟨0xf004, 3, 2⟩] 0xf004 3
end UPProtocol.Wires.Serialized.CIHeldP088

/-! #### P089 pins `Wires.Rpc.Packet.outer` d=1. Clusters: HOLD-RT2-Q120. Source
`UPProtocol/Thm/Wires/Serialized.lean:990` (verbatim). -/
namespace UPProtocol.Wires.Serialized.CIHeldP089
open E2E
open Replay
private def errOf {ε α : Type} : Except ε α → Option ε
  | .error e => some e
  | .ok _ => none
private def rawFmt : Format := ⟨.raw, 0xf002, 1, false, false⟩
private def respDep (e c : Option Format) : Rpc.Deployment :=
  ⟨none, [(0xf006, ⟨0xf002, 2, 1, e.map Format.grammarId, c.map Format.grammarId⟩)]⟩
private def rawResp (pmax : Nat) : Composition Bytes :=
  ⟨bytesContract rawFmt, respDep none none, 0xf006, .response, pmax, 100, none, none,
    ⟨respDep none none, [(0xf006, 100)], []⟩⟩
private def cl : Rpc.Client :=
  { tenure := ⟨1, 7, 0⟩, plan := ⟨⟨.response, 1, none, .explicitNone⟩, [], .unconfigured⟩,
    clientID := 1, sent := ⟨0, 1⟩, deadline := 20 }
private def onePkt : Rpc.Packet := ⟨List.replicate 49 0, ⟨"s", 1, 1, 1, 1⟩, none, 0xf006, true⟩
#guard errOf (checkReply cl (rawResp 48) onePkt true) == some .setup
end UPProtocol.Wires.Serialized.CIHeldP089

/-! #### P090 pins `Wires.Rpc.Packet.outer` d=1. Clusters: HOLD-RT2-Q120. Source
`UPProtocol/Thm/Wires/Serialized.lean:991` (verbatim). -/
namespace UPProtocol.Wires.Serialized.CIHeldP090
open E2E
open Replay
private def errOf {ε α : Type} : Except ε α → Option ε
  | .error e => some e
  | .ok _ => none
private def rawFmt : Format := ⟨.raw, 0xf002, 1, false, false⟩
private def respDep (e c : Option Format) : Rpc.Deployment :=
  ⟨none, [(0xf006, ⟨0xf002, 2, 1, e.map Format.grammarId, c.map Format.grammarId⟩)]⟩
private def rawResp (pmax : Nat) : Composition Bytes :=
  ⟨bytesContract rawFmt, respDep none none, 0xf006, .response, pmax, 100, none, none,
    ⟨respDep none none, [(0xf006, 100)], []⟩⟩
private def cl : Rpc.Client :=
  { tenure := ⟨1, 7, 0⟩, plan := ⟨⟨.response, 1, none, .explicitNone⟩, [], .unconfigured⟩,
    clientID := 1, sent := ⟨0, 1⟩, deadline := 20 }
private def onePkt : Rpc.Packet := ⟨List.replicate 49 0, ⟨"s", 1, 1, 1, 1⟩, none, 0xf006, true⟩
#guard errOf (checkReply cl (rawResp 100) onePkt true) != some .setup
end UPProtocol.Wires.Serialized.CIHeldP090

/-! #### P091 (Wave 0A v2 behavioural pin) pins `Safety.attemptMember` d=0 (hand-written). A current
handle on a passing setup runs its routes; a stale handle is refused as consumed without a
check; a failing preflight advances the handle. Fixtures are the `Regression` fixtures of
`UPProtocol/Thm/Safety/Startup.lean:1924-1969`. -/
namespace UPProtocol.Safety.Regression.CIHeldP091
/-- Fixture timing with a finite detection bound. -/
private def timing : Timing :=
  { clock := ⟨1, 65535⟩, binding := .pull true, deadline := 1024, latency := 24,
    resolution := 2, publication := some 10 }

/-- Fixture functional settings. -/
private def qos : QoS :=
  { depth := 1, priority := .cs4, reliable := true, dropOldest := false, timing := some timing }

/-- Fixture part and package revisions. -/
private def parts : List Source := [.package 7 2, .part 8 3]

/-- An assured route with established timing and assurance support. -/
private def route : Route :=
  { routeId := 12, key := 19, requested := qos, offered := qos, finite := some (.response 182),
    endingSources := ⟨some (some (.declared 1)), none⟩, endingContext := some (1, .eligible),
    responseBound := some 182, assurance := some .asilB, assessed := some .asilB,
    budget := some 1134, sources := parts, fact := none, contexts := [6],
    timingSupport := { phases := .given [1], reset := .given (.scope 3),
                       faults := .given [5, 7], configuration := .given (.package 7 2),
                       record := .given (.part 8 3, .established) },
    assuranceSupport := { configuration := .given (.package 7 2),
                          record := .given (.package 7 2, .established) } }

/-- A revision-bound compatibility statement from the supplier. -/
private def compat : CompatRecord :=
  { package := .package 7 2, releaser := .supported, components := [.part 8 3], contexts := [6] }

/-- Fixture evidence that passes every Locked check. -/
private def evidence : Evidence :=
  { declared := parts, graph := some parts, members := some parts, asil := true,
    packages := [{ id := 7, revision := 2, authority := some .supported }],
    level := some .b, compatibility := [.package 7 2], compatRecords := [compat],
    certificates := [⟨12, .timing (.response 182), route.timingSupport, [6, 7]⟩,
      ⟨12, .assurance .asilB, route.assuranceSupport, [6, 7]⟩] }

/-- A Locked setup that enters runtime mode. -/
private def setup : Setup :=
  { mode := .locked, routes := [route], evidence, capacity := 4096, provider := 4,
    reachability := [⟨.route 12, .release, 77, [1], [1, 2]⟩],
    operations := [1, 2].map (fun op =>
      ⟨.package 7 2, .supported, .part 8 3, .route 12, .release, 77, op⟩),
    contract := .package 7 2, utcNs := some 0, releaseDay := 0, check := ⟨4, .package 7 2, true⟩,
    placed := true }


#guard (attemptMember ⟨1, 0, 0, setup⟩).phase == .running [route] &&
  (attemptMember ⟨1, 0, 0, setup⟩).errors.isEmpty &&
  (attemptMember ⟨1, 0, 0, setup⟩).stored.isSome
#guard (attemptMember ⟨1, 0, 1, setup⟩).phase == .init 0 &&
  (attemptMember ⟨1, 0, 1, setup⟩).errors == [(.setup, .consumed)] &&
  (attemptMember ⟨1, 0, 1, setup⟩).stored.isNone
#guard (attemptMember ⟨1, 3, 3, { setup with utcNs := none }⟩).phase == .init 4 &&
  (attemptMember ⟨1, 3, 3, { setup with utcNs := none }⟩).errors ==
    [(.transport, .clocks 4 .nonSetter)]
end UPProtocol.Safety.Regression.CIHeldP091

/-! #### P092 (Wave 0A v2 behavioural pin) pins `Safety.attemptMember` d=2 (via `enterGroup` and
`runMembers`). Source `UPProtocol/Thm/Safety/Startup.lean:2414` (verbatim guard, fixtures from
lines 1924-1969 and 2408-2412): a non-empty member list passes the storage preflight and
attempts members 1 and 2. -/
namespace UPProtocol.Safety.Regression.CIHeldP092
/-- Fixture timing with a finite detection bound. -/
private def timing : Timing :=
  { clock := ⟨1, 65535⟩, binding := .pull true, deadline := 1024, latency := 24,
    resolution := 2, publication := some 10 }

/-- Fixture functional settings. -/
private def qos : QoS :=
  { depth := 1, priority := .cs4, reliable := true, dropOldest := false, timing := some timing }

/-- Fixture part and package revisions. -/
private def parts : List Source := [.package 7 2, .part 8 3]

/-- An assured route with established timing and assurance support. -/
private def route : Route :=
  { routeId := 12, key := 19, requested := qos, offered := qos, finite := some (.response 182),
    endingSources := ⟨some (some (.declared 1)), none⟩, endingContext := some (1, .eligible),
    responseBound := some 182, assurance := some .asilB, assessed := some .asilB,
    budget := some 1134, sources := parts, fact := none, contexts := [6],
    timingSupport := { phases := .given [1], reset := .given (.scope 3),
                       faults := .given [5, 7], configuration := .given (.package 7 2),
                       record := .given (.part 8 3, .established) },
    assuranceSupport := { configuration := .given (.package 7 2),
                          record := .given (.package 7 2, .established) } }

/-- A revision-bound compatibility statement from the supplier. -/
private def compat : CompatRecord :=
  { package := .package 7 2, releaser := .supported, components := [.part 8 3], contexts := [6] }

/-- Fixture evidence that passes every Locked check. -/
private def evidence : Evidence :=
  { declared := parts, graph := some parts, members := some parts, asil := true,
    packages := [{ id := 7, revision := 2, authority := some .supported }],
    level := some .b, compatibility := [.package 7 2], compatRecords := [compat],
    certificates := [⟨12, .timing (.response 182), route.timingSupport, [6, 7]⟩,
      ⟨12, .assurance .asilB, route.assuranceSupport, [6, 7]⟩] }

/-- A Locked setup that enters runtime mode. -/
private def setup : Setup :=
  { mode := .locked, routes := [route], evidence, capacity := 4096, provider := 4,
    reachability := [⟨.route 12, .release, 77, [1], [1, 2]⟩],
    operations := [1, 2].map (fun op =>
      ⟨.package 7 2, .supported, .part 8 3, .route 12, .release, 77, op⟩),
    contract := .package 7 2, utcNs := some 0, releaseDay := 0, check := ⟨4, .package 7 2, true⟩,
    placed := true }


private def groupCall (mode : Mode) (partialRun : Bool) : GroupCall :=
  let a := { setup with mode }
  let b := if partialRun then { a with utcNs := none } else a
  ⟨mode, [⟨1, 0, 0, a⟩, ⟨2, 1, 1, b⟩, ⟨3, 2, 2, a⟩], [4, 5], 4096, setup.repository, []⟩
#guard
  let g := groupCall .locked true
  let c := requiredGroupCapacity g
  let out := enterGroup { g with capacity := c }
  enterGroup { g with capacity := c - 1 } == ⟨[], false, some .storage, none⟩ &&
  !out.success && out.outcomes.map GroupOutcome.phase == [.running [route], .init 2, .init 2] &&
  out.outcomes.map GroupOutcome.attempted == [true, true, false] &&
  out.outcomes.map GroupOutcome.errors == [[], [(.transport, .clocks 4 .nonSetter)], []] &&
  out.report.any fun r => groupRows r ≤ c && r.finalCheck == .failed &&
    r.findings.map Prod.fst == [2, 3, 4, 5] && r.refusals.map Prod.fst == [2, 3, 4, 5]
end UPProtocol.Safety.Regression.CIHeldP092

/-! #### P093 (Wave 0A v2 behavioural pin) pins `Profile.Execution.Rpc.deliverIngress` d=1 (via
`stepProfile` `.deliver`). Source `UPProtocol/Thm/Profile/Execution/Rpc.lean:2387` (verbatim
guard, fixtures 2332-2386): a tied CRC-checked response completes the pending call. -/
namespace UPProtocol.Profile.Execution.Rpc.CIHeldP093
open UPProtocol.Execution
open UPProtocol.Execution.Rpc
open UPProtocol.Wires.E2E
private def pSrc : Uri := ⟨"a", 5, 1, 1, 0⟩
private def pMeth : Uri := ⟨"b", 7, 1, 1, 1⟩
private def pBare : Uri := { pMeth with host := "" }
private def pInv : Invocation := { method := pMeth, source := pSrc, micros := 10000 }
private def pProtInv : Invocation := { pInv with protectedRoute := true, localAuthority := "b" }
private def pAns : Response :=
  ⟨1, 0, pMeth, pSrc, 10, .cs4, some 0, some [1], none⟩
private def pPlan : Plan :=
  let key : RouteKey := ⟨.response,1,none,.named "b"⟩
  ⟨key,[⟨"server",rawFields pMeth,key,.name "b"⟩],.name "b"⟩
private def pTag : RequestTag := ⟨4,⟨2,3⟩⟩
private def rpcBytes (kind : Kind) (cap bound : Nat) (alloc detail : Bool := false) :
    UPProtocol.Wires.Serialized.Composition UPProtocol.Wires.Bytes :=
  let raw : UPProtocol.Wires.Serialized.Format := ⟨.raw,0xf002,1,false,alloc⟩
  let err := if detail then some raw else none
  let dep : UPProtocol.Wires.Rpc.Deployment :=
    ⟨none,[(0xf001,⟨0xf002,2,1,err.map (·.grammarId),none⟩)]⟩
  ⟨UPProtocol.Wires.Serialized.bytesContract raw,dep,0xf001,kind,cap,bound,
    err,none,⟨dep,[(0xf001,cap)],[]⟩⟩
private def pWire : Composition := .serialized (rpcBytes .response 64 64)
private def pCfg : Protection := ⟨pMeth,"client",pPlan,⟨952193790,[952193790]⟩,pTag,pWire⟩
private def pBinding : Binding := { protection := some pCfg }
private def pBase (i : Invocation) (peer : Option PeerTie := none)
    (binding : Binding := pBinding) : ProfileSystem :=
  runProfile [(.both 100, .invoke false i peer binding), (.both 100, .act false 0 (.submit .ok))]
private def withCRC (head body : UPProtocol.Wires.Bytes) : UPProtocol.Wires.Bytes :=
  head ++ UPProtocol.Wires.writeBE 8 (crc (head ++ body)).toNat ++ body
private def pReply (row status kind : Nat) (body : UPProtocol.Wires.Bytes)
    (tag : RequestTag := pTag) (server : Nat := 952193790) : UPProtocol.Wires.Bytes :=
  let be := UPProtocol.Wires.writeBE
  withCRC (be 4 server ++ be 4 (48 + body.length) ++ be 6 tag.sent.counter ++
    be 10 tag.sent.incarnation ++ be 4 tag.client ++ [3] ++ be 1 row ++ be 2 status ++
    be 1 kind ++ List.replicate 7 0) body
private def pEv (response : Response) (packet : UPProtocol.Wires.Bytes) : ArrivalEvidence :=
  { response, responseCreatedAt := 101, outer := some (.serialized 0xf001 packet true) }
private def pAbsent (code : RawCode) : ArrivalEvidence :=
  { response := { pAns with code := some code, body := none }, responseCreatedAt := 101,
    outer := none }
private def pAborted : Response := { pAns with code := some 10, body := none }
private def pAdv (k : Nat) : ArrivalEvidence := pEv pAborted (pReply 3 10 k [])
private def pFinal (k : Nat) : ArrivalEvidence := pEv pAborted (pReply 2 10 k [])
private def pOk : ArrivalEvidence := pEv pAns (pReply 0 0 0 [1])
private def pPlain : ArrivalEvidence :=
  { response := pAns, responseCreatedAt := 101, outer := some (.serialized 0 [1] true) }
private def pAll : Pass :=
  { ready := [.request, .result, .callback], waiting := [], nonwaiting := true }
private def pOutcome (m : ProfileSystem) : Option ProfileEnd :=
  (m.slots false).bind ProfileSlot.outcome
private def pDelivOk : Option ProfileEnd := some (.delivered ⟨0, some [1], none, none, none⟩)
private def pExpired : Option ProfileEnd :=
  some (.delivered (ProfileDelivery.ofUCode .deadlineExceeded))
private def sendTo (m : ProfileSystem) (e : ArrivalEvidence) (w : Nat := 102) : ProfileSystem :=
  stepProfile m (.both w) (.deliver false 0 e)

#guard pOutcome (sendTo (pBase pProtInv) pOk) == pDelivOk
end UPProtocol.Profile.Execution.Rpc.CIHeldP093

/-! #### P094 (Wave 0A v2 behavioural pin) pins `Profile.Execution.Rpc.deliverIngress` d=1
(hand-written from `clock_domains_failed_read_and_rollback`,
`UPProtocol/Thm/Profile/Execution/Rpc.lean:2438`): after a failed wall read expires the call, a
recovered success is refused as late, counted once and returned, without reviving the call. -/
namespace UPProtocol.Profile.Execution.Rpc.CIHeldP094
open UPProtocol.Execution
open UPProtocol.Execution.Rpc
open UPProtocol.Wires.E2E
private def pSrc : Uri := ⟨"a", 5, 1, 1, 0⟩
private def pMeth : Uri := ⟨"b", 7, 1, 1, 1⟩
private def pBare : Uri := { pMeth with host := "" }
private def pInv : Invocation := { method := pMeth, source := pSrc, micros := 10000 }
private def pProtInv : Invocation := { pInv with protectedRoute := true, localAuthority := "b" }
private def pAns : Response :=
  ⟨1, 0, pMeth, pSrc, 10, .cs4, some 0, some [1], none⟩
private def pPlan : Plan :=
  let key : RouteKey := ⟨.response,1,none,.named "b"⟩
  ⟨key,[⟨"server",rawFields pMeth,key,.name "b"⟩],.name "b"⟩
private def pTag : RequestTag := ⟨4,⟨2,3⟩⟩
private def rpcBytes (kind : Kind) (cap bound : Nat) (alloc detail : Bool := false) :
    UPProtocol.Wires.Serialized.Composition UPProtocol.Wires.Bytes :=
  let raw : UPProtocol.Wires.Serialized.Format := ⟨.raw,0xf002,1,false,alloc⟩
  let err := if detail then some raw else none
  let dep : UPProtocol.Wires.Rpc.Deployment :=
    ⟨none,[(0xf001,⟨0xf002,2,1,err.map (·.grammarId),none⟩)]⟩
  ⟨UPProtocol.Wires.Serialized.bytesContract raw,dep,0xf001,kind,cap,bound,
    err,none,⟨dep,[(0xf001,cap)],[]⟩⟩
private def pWire : Composition := .serialized (rpcBytes .response 64 64)
private def pCfg : Protection := ⟨pMeth,"client",pPlan,⟨952193790,[952193790]⟩,pTag,pWire⟩
private def pBinding : Binding := { protection := some pCfg }
private def pBase (i : Invocation) (peer : Option PeerTie := none)
    (binding : Binding := pBinding) : ProfileSystem :=
  runProfile [(.both 100, .invoke false i peer binding), (.both 100, .act false 0 (.submit .ok))]
private def withCRC (head body : UPProtocol.Wires.Bytes) : UPProtocol.Wires.Bytes :=
  head ++ UPProtocol.Wires.writeBE 8 (crc (head ++ body)).toNat ++ body
private def pReply (row status kind : Nat) (body : UPProtocol.Wires.Bytes)
    (tag : RequestTag := pTag) (server : Nat := 952193790) : UPProtocol.Wires.Bytes :=
  let be := UPProtocol.Wires.writeBE
  withCRC (be 4 server ++ be 4 (48 + body.length) ++ be 6 tag.sent.counter ++
    be 10 tag.sent.incarnation ++ be 4 tag.client ++ [3] ++ be 1 row ++ be 2 status ++
    be 1 kind ++ List.replicate 7 0) body
private def pEv (response : Response) (packet : UPProtocol.Wires.Bytes) : ArrivalEvidence :=
  { response, responseCreatedAt := 101, outer := some (.serialized 0xf001 packet true) }
private def pAbsent (code : RawCode) : ArrivalEvidence :=
  { response := { pAns with code := some code, body := none }, responseCreatedAt := 101,
    outer := none }
private def pAborted : Response := { pAns with code := some 10, body := none }
private def pAdv (k : Nat) : ArrivalEvidence := pEv pAborted (pReply 3 10 k [])
private def pFinal (k : Nat) : ArrivalEvidence := pEv pAborted (pReply 2 10 k [])
private def pOk : ArrivalEvidence := pEv pAns (pReply 0 0 0 [1])
private def pPlain : ArrivalEvidence :=
  { response := pAns, responseCreatedAt := 101, outer := some (.serialized 0 [1] true) }
private def pAll : Pass :=
  { ready := [.request, .result, .callback], waiting := [], nonwaiting := true }
private def pOutcome (m : ProfileSystem) : Option ProfileEnd :=
  (m.slots false).bind ProfileSlot.outcome
private def pDelivOk : Option ProfileEnd := some (.delivered ⟨0, some [1], none, none, none⟩)
private def pExpired : Option ProfileEnd :=
  some (.delivered (ProfileDelivery.ofUCode .deadlineExceeded))
private def sendTo (m : ProfileSystem) (e : ArrivalEvidence) (w : Nat := 102) : ProfileSystem :=
  stepProfile m (.both w) (.deliver false 0 e)

#guard
  let rollFail := stepProfile (pBase pProtInv) ⟨some 99, none⟩ .closeDue
  let recovered := stepProfile rollFail (.both 106) (.deliver false 0 pOk)
  pOutcome recovered == pExpired && recovered.ingress.lateResponses == 1 &&
    recovered.ingress.totalClientRefusals == 1 &&
    recovered.returns.charged == [(0, .client pAns.source pAns.id)]
end UPProtocol.Profile.Execution.Rpc.CIHeldP094

/-! #### P095 (Wave 0A v2 behavioural pin) pins `Profile.Execution.Rpc.serverComplete` d=1 and
`Profile.Execution.Rpc.ProfileSystem.freshAnswerId` d=2 (hand-written; fixtures after
`UPProtocol/Examples/Profile.lean:664-668` and `:856-859`). An admitted plain request completes
with the handler's record under the issuer's fresh odd response IDs; the handler is released;
completion without a handler is refused. -/
namespace UPProtocol.Profile.Execution.Rpc.CIHeldP095
open UPProtocol.Execution
open UPProtocol.Execution.Rpc
open UPProtocol.Wires.E2E
private def rpcMethodUri : UPProtocol.Execution.Uri :=
  { host := "srv", service := 1, instanceId := 1, major := 1, resource := 1 }
private def rpcCallerUri : UPProtocol.Execution.Uri :=
  { host := "cli", service := 2, instanceId := 1, major := 1, resource := 0 }
private def plainServer : ProfileSystem :=
  stepProfile {} (.both 100) (.register rpcMethodUri .record)
private def plainReq (id : Nat) : ServerRequest :=
  { id, method := rpcMethodUri, source := rpcCallerUri, createdAt := 100, ttl := 10,
    payload := some (.serialized 0 [1] true) }
private def admitted (m : ProfileSystem) (id : Nat) : ProfileSystem :=
  stepProfile m (.both 101) (.serverAdmit (plainReq id) true)
private def completed (m : ProfileSystem) : ProfileSystem :=
  stepProfile m (.both 102) (.serverComplete (.success [42]) true)

#guard
  let one := completed (admitted plainServer 0)
  let two := completed (admitted one 1)
  one.handler.isNone && one.handlerTag.isNone && one.dispatched == [0] &&
    two.serverAnswers.map (fun a => (a.response.id, a.response.reqid, a.response.code)) ==
      [(1, 0, some 0), (3, 1, some 0)] &&
    two.answerNext == 2 && two.freshAnswerId == 5
#guard (completed plainServer).refusals == [.failedPrecondition] &&
  (completed plainServer).serverAnswers == []
end UPProtocol.Profile.Execution.Rpc.CIHeldP095

/-! #### P096 (Wave 0A v2 behavioural pin) pins `Transport.SomeIp.receiveEvent` d=1 and
`Transport.SomeIp.eventMessage` d=2 (via `ingest` `.dispatch` with `kind == 2`). Source
`UPProtocol/Examples/Transport.lean:957-961` (verbatim guards; fixtures from lines 42-43, 66,
761-782): a complete 16-byte event wire is delivered to a push listener and a pull FIFO; a full
pull store counts `eventNotDelivered`; a nonzero return code counts `eventRefused`. -/
namespace UPProtocol.Transport.Examples.WireTrace.CIHeldP096
open UPProtocol.Transport.Classic
open UPProtocol.Transport.SomeIp
private def config : Classic.Config :=
  { mapping := .cloudEvents, localName := some "local", limit := 1, claims := [(7,3)] }
private def service := (Classic.register { config } registration).2
private def stock : SomeIp.Wire :=
  { service := 3, resource := 7, client := 17, session := 1, major := 1, kind := 0 }
private def pushService : SomeIp.Service :=
  { classic := service, mechanism := .push, bound := 1 }
private def pullService := { pushService with mechanism := Mechanism.pull }
private def event : Contract :=
  { method with kind := .publish, address := publication.source }
private def eventWire : SomeIp.Wire :=
  { stock with service := 0x3BA, resource := 0x9876, major := 3, kind := 2
               client := 0, session := 0 }

#guard (ingest event pushService (runtime 1000) eventWire.bytes).classic.owed.length == 1
#guard (ingest event pullService (runtime 1000) eventWire.bytes).classic.fifo.length == 1
#guard (ingest event { pullService with bound := 0 } (runtime 1000) eventWire.bytes).cache.counts
  == [.eventNotDelivered]
#guard (ingest event pushService (runtime 1000) (eventWire.bytes.set 15 1)).cache.counts ==
  [.eventRefused]
end UPProtocol.Transport.Examples.WireTrace.CIHeldP096

/-! #### P097 (Wave 0A v2 behavioural pin) pins `Transport.SomeIp.eventMessage` d=0 and
`Transport.SomeIp.receiveEvent` d=0 (hand-written, direct calls with the P096 fixtures): the
reconstructed Publish keeps the contract's source, kind and TTL and has no sink; a wrong
resource yields no message and counts one refusal. -/
namespace UPProtocol.Transport.Examples.WireTrace.CIHeldP097
open UPProtocol.Transport.Classic
open UPProtocol.Transport.SomeIp
private def config : Classic.Config :=
  { mapping := .cloudEvents, localName := some "local", limit := 1, claims := [(7,3)] }
private def service := (Classic.register { config } registration).2
private def stock : SomeIp.Wire :=
  { service := 3, resource := 7, client := 17, session := 1, major := 1, kind := 0 }
private def pushService : SomeIp.Service :=
  { classic := service, mechanism := .push, bound := 1 }
private def pullService := { pushService with mechanism := Mechanism.pull }
private def event : Contract :=
  { method with kind := .publish, address := publication.source }
private def eventWire : SomeIp.Wire :=
  { stock with service := 0x3BA, resource := 0x9876, major := 3, kind := 2
               client := 0, session := 0 }

#guard (eventMessage event (runtime 1000) 0 eventWire none).any fun m =>
  m.source == publication.source && m.kind == .publish && m.sink == none &&
    m.ttl == some event.ttl
#guard (eventMessage event (runtime 1000) 0 { eventWire with resource := 1 } none).isNone
#guard (receiveEvent event pullService (runtime 1000) eventWire none).cache.next == 1 &&
  (receiveEvent event pullService (runtime 1000) eventWire none).classic.fifo.length == 1
#guard (receiveEvent event pullService (runtime 1000) { eventWire with resource := 1 }
  none).cache.counts == [.eventRefused]
end UPProtocol.Transport.Examples.WireTrace.CIHeldP097

/-! #### P098 (Wave 0A v2 behavioural pin) pins `Transport.SomeIp.applySdResult` d=0 (hand-written;
SD fixtures from `UPProtocol/Examples/Transport.lean:1372-1374`). A uniquely attributed late Ack
is applied once and records its late decision; a repeat is ignored; a Nack records no late
decision; an unattributed key or a service without a selector is unchanged. -/
namespace UPProtocol.Transport.Examples.CIHeldP098
open UPProtocol.Transport.SomeIp
private def sdTarget : SdTarget := ⟨method.server,3,1,1,1⟩
private def sdEcho : SdKey := ⟨sdTarget,1⟩
private def sdOld : SdAttempt := ⟨1,10,sdEcho,true⟩
private def plain : Service := (rpc 0).service
private def selected : Service := { plain with selector := some ⟨[sdOld],[]⟩ }
#guard
  let s1 := applySdResult selected sdEcho true
  s1.sdApplied == [(sdOld, true)] && s1.lateAcks == [⟨sdOld, 1⟩] &&
    applySdResult s1 sdEcho true == s1
#guard
  let s1 := applySdResult selected sdEcho false
  s1.sdApplied == [(sdOld, false)] && s1.lateAcks == []
#guard applySdResult selected { sdEcho with counter := 2 } true == selected &&
  applySdResult plain sdEcho true == plain
end UPProtocol.Transport.Examples.CIHeldP098

/-! #### P099 (Wave 0A v2 behavioural pin) pins `Execution.Discovery.returning` d=2 (via `visit`
`.root`/`.finish`, `pathValid` and `candidates`). Source
`UPProtocol/Thm/Execution/Discovery.lean:1669` and `:1739-1742` (verbatim guards; `Controls`
fixtures 1624-1664): a resolving search merges the root's returned rows with the local winner. -/
namespace UPProtocol.Execution.Discovery.Controls.CIHeldP099
private def ha : Host := ⟨"a", by decide⟩
private def hb : Host := ⟨"b", by decide⟩
private def hc : Host := ⟨"c", by decide⟩
private def leaf : Site := { host := ha, parent := some hb }
private def parent : Site := { host := hb, parent := none }
private def a : Topic :=
  ⟨⟨"a", 1, 1, 1, 32768⟩, 32768, "A", "Event", ["front"], some 1, 0⟩
private def svc : Uri := { a.uri with resource := 0 }
private def remote : Uri := { svc with host := "b" }
private def localSvc : Uri := { svc with host := "" }
private def wildcard : Uri := ⟨"*", 1, 65535, 255, 65535⟩
private def findQ : Query :=
  { site := leaf, policy := fun _ => .visible, method := .find, pattern := some wildcard
    recursive := true, permitted := true, level := 1, ttl := 500 }
private def service (u : Uri) : Entry := fromParent 0 0 0 (.service u) .localAuth
private def hit := service svc
private def d (child server : Host) (m : Method) (t ttl : Nat) : Dispatch :=
  ⟨child, server, m, some wildcard, t, ttl⟩
private def answer (site : Site) (rows : List Entry) (grant : Dispatch) (full : Bool) : Level :=
  ⟨site, rows, ⟨grant, full⟩, none⟩
private def finish (s : Search) (t := 0) : Option Result := (visit s t (.finish)).result
private def queryParent (q : Query) (rows : List Entry) (full : Bool) : Search :=
  visit (start q 0 [hit]) 1 (.root (answer parent rows (d ha hb .find 0 500) full))
private def mixed (v : Visibility) (now : Nat := 1) : Option Result :=
  let query := { findQ with policy := fun u => if u == remote then v else .visible }
  finish (queryParent query [service remote] true) now

#guard mixed .visible == some (.data [.service svc, .service remote])
#guard finish (queryParent findQ [service localSvc] true) 1 ==
  some (.data [.service svc, .service remote])
end UPProtocol.Execution.Discovery.Controls.CIHeldP099

/-! #### P100 (Wave 0A v2 behavioural pin) pins `Execution.Discovery.returning` d=0 (hand-written,
direct calls with the P099 fixtures): a fully scoped root level returns its encoded rows; a
level without full scope or with a reply outside its grant returns nothing. -/
namespace UPProtocol.Execution.Discovery.Controls.CIHeldP100
private def ha : Host := ⟨"a", by decide⟩
private def hb : Host := ⟨"b", by decide⟩
private def hc : Host := ⟨"c", by decide⟩
private def leaf : Site := { host := ha, parent := some hb }
private def parent : Site := { host := hb, parent := none }
private def a : Topic :=
  ⟨⟨"a", 1, 1, 1, 32768⟩, 32768, "A", "Event", ["front"], some 1, 0⟩
private def svc : Uri := { a.uri with resource := 0 }
private def remote : Uri := { svc with host := "b" }
private def localSvc : Uri := { svc with host := "" }
private def wildcard : Uri := ⟨"*", 1, 65535, 255, 65535⟩
private def findQ : Query :=
  { site := leaf, policy := fun _ => .visible, method := .find, pattern := some wildcard
    recursive := true, permitted := true, level := 1, ttl := 500 }
private def service (u : Uri) : Entry := fromParent 0 0 0 (.service u) .localAuth
private def hit := service svc
private def d (child server : Host) (m : Method) (t ttl : Nat) : Dispatch :=
  ⟨child, server, m, some wildcard, t, ttl⟩
private def answer (site : Site) (rows : List Entry) (grant : Dispatch) (full : Bool) : Level :=
  ⟨site, rows, ⟨grant, full⟩, none⟩
private def finish (s : Search) (t := 0) : Option Result := (visit s t (.finish)).result
private def queryParent (q : Query) (rows : List Entry) (full : Bool) : Search :=
  visit (start q 0 [hit]) 1 (.root (answer parent rows (d ha hb .find 0 500) full))
private def mixed (v : Visibility) (now : Nat := 1) : Option Result :=
  let query := { findQ with policy := fun u => if u == remote then v else .visible }
  finish (queryParent query [service remote] true) now

private def rootLevel (full : Bool) (reply : Option (Nat × Nat)) : Level :=
  ⟨parent, [service remote], ⟨d ha hb .find 0 500, full⟩, reply⟩
#guard (returning findQ 1 leaf [rootLevel true none]).any fun es => es.length == 1
#guard (returning findQ 1 leaf [rootLevel false none]).isNone
#guard (returning findQ 1 leaf [rootLevel true (some (0, 600))]).isNone
#guard returning findQ 1 leaf [] == some []
end UPProtocol.Execution.Discovery.Controls.CIHeldP100

/-! #### P101 (Wave 0A v2 behavioural pin) pins `Execution.Subscription.applyPeer` d=1 and
`Execution.Subscription.reset` d=1 (via `step` `.peer` and `.reset 0`). Source
`UPProtocol/Thm/Execution/Subscription.lean:1524-1525` (verbatim guards; fixture `six` from line
1428): a peer command applied after its RPC deadline is dropped, one within it is applied, and
reset keeps the transit entry. -/
namespace UPProtocol.Execution.Subscription.CIHeldP101
private def six : Policy := { rpcTimeout := some 360000 }
#guard (run { rpcTimeout := some 2 } [.join 1 {}, .reset 0, .tick 3, .peer 0]).peer = none
#guard (run six [.join 1 {}, .reset 0, .tick 310000, .peer 0]).peer = some {}
end UPProtocol.Execution.Subscription.CIHeldP101

/-! #### P102 (Wave 0A v2 behavioural pin) pins `Execution.Subscription.reset` d=0 and
`Execution.Subscription.applyPeer` d=0 (hand-written, direct calls): reset clears holders and
calls, logs `cleared` then `ok`, advances the episode and keeps peer state; a stop command
clears the peer. -/
namespace UPProtocol.Execution.Subscription.CIHeldP102
private def granted : State := run {} [.join 1 {}, .peer 0, .reply 0 (Reply.ok {} .active)]
#guard granted.peer == some {} && granted.read 1 == .active
#guard
  let r := reset {} granted
  r.holders == [] && r.calls == [] && r.peer == granted.peer && r.transit == granted.transit &&
    r.episode == granted.episode + 1 && r.log.getLast? == some .ok &&
    r.log.contains .cleared && r.nextCmd == granted.nextCmd
#guard (step {} granted (.reset 1)).log.getLast? == some (.error .permissionDenied)
#guard
  let stopping := step {} granted (.leave 1)
  (applyPeer {} stopping 1).peer == none && (applyPeer {} stopping 7).peer == stopping.peer &&
    (applyPeer {} stopping 7).transit.length == stopping.transit.length
end UPProtocol.Execution.Subscription.CIHeldP102

/-! #### P103 (Wave 0A v2 behavioural pin) pins `Execution.Subscription.settleStop` d=1 (OQ-44; via
`step` `.reply` on a retained stop record). Hand-written: a confirmed stop within its deadline
settles exactly once; a later duplicate is ignored; a failed stop ends the RPC without settling. -/
namespace UPProtocol.Execution.Subscription.CIHeldP103
private def stopping : State :=
  run {} [.join 1 {}, .peer 0, .reply 0 (Reply.ok {} .active), .leave 1]
#guard stopping.pendingStops.length == 1 && stopping.settledStops == []
#guard
  let done := step {} stopping (.reply 1 .confirmed)
  done.pendingStops == [] && done.settledStops == stopping.pendingStops &&
    done.stopRecords.all (·.terminal) &&
    (step {} done (.reply 1 .confirmed)).settledStops == done.settledStops
#guard
  let failed := step {} stopping (.reply 1 .failure)
  failed.settledStops == [] && failed.pendingStops == stopping.pendingStops &&
    failed.stopRecords.all (·.terminal)
end UPProtocol.Execution.Subscription.CIHeldP103

/-! #### P104 (Wave 0A v2 behavioural pin) pins `Transport.SomeIp.reversePreflight` d=1 (HOLD-SC-04
refusal precedence, via `reverseClaim`). Source `UPProtocol/Thm/Transport/SomeIp.lean:1251-1262`
(verbatim guards; fixtures 1237-1250): row 7 refuses an unreachable connectionless client with
`Unavailable`, counts once and keeps the journal; a reachable or unrelated endpoint proceeds. -/
namespace UPProtocol.Transport.SomeIp.CIHeldP104
private def udpStock : Wire :=
  { service := 3, resource := 7, client := 17, session := 1, major := 1, kind := 0 }
private def udpActive : Cache :=
  activate (reserve method {} (runtime 1000) udpStock .accepted) 0
private def udpReq : Message :=
  ((byTenure udpActive 0).map (·.draft.request)).getD request
private def udpResp : Message :=
  reply udpReq ⟨0x44C7000, 0x8000000000000012⟩ .ok
private def udpRespExpired : Message :=
  { udpResp with id := ⟨0x3847000, 0x8000000000000013⟩, ttl := some 500 }
private def udpClientEp : Endpoint := ⟨"client", 30501⟩
private def otherEp : Endpoint := ⟨"client", 30599⟩
private def errOf {α : Type} : Except UCode α → Option UCode
  | .error e => some e
  | .ok _ => none

#guard ((byTenure udpActive 0).bind (·.draft.connection)) == none
#guard errOf (reverseClaim method udpActive (runtime 1100) udpResp [udpClientEp]).1 ==
  some .unavailable
#guard (reverseClaim method udpActive (runtime 1100) udpResp [udpClientEp]).2.journal ==
  udpActive.journal
#guard (reverseClaim method udpActive (runtime 1100) udpResp [udpClientEp]).2.counts ==
  [.responseRefused]
#guard (reverseClaim method udpActive (runtime 1100) udpResp []).1.toOption.isSome
#guard (reverseClaim method udpActive (runtime 1100) udpResp [otherEp]).1.toOption.isSome
end UPProtocol.Transport.SomeIp.CIHeldP104

/-! #### P105 (Wave 0A v2 behavioural pin) pins `Transport.SomeIp.reversePreflight` d=1 (HOLD-SC-04
refusal precedence, via `reverseClaim`). Source `UPProtocol/Thm/Transport/SomeIp.lean:1264-1274`
(verbatim guards; fixtures 1237-1250): row 5 `DeadlineExceeded` precedes row 7 `Unavailable`; a
noncanonical status is row 4 `OutOfRange` ahead of both; row 3 `NotFound` precedes row 4. -/
namespace UPProtocol.Transport.SomeIp.CIHeldP105
private def udpStock : Wire :=
  { service := 3, resource := 7, client := 17, session := 1, major := 1, kind := 0 }
private def udpActive : Cache :=
  activate (reserve method {} (runtime 1000) udpStock .accepted) 0
private def udpReq : Message :=
  ((byTenure udpActive 0).map (·.draft.request)).getD request
private def udpResp : Message :=
  reply udpReq ⟨0x44C7000, 0x8000000000000012⟩ .ok
private def udpRespExpired : Message :=
  { udpResp with id := ⟨0x3847000, 0x8000000000000013⟩, ttl := some 500 }
private def udpClientEp : Endpoint := ⟨"client", 30501⟩
private def otherEp : Endpoint := ⟨"client", 30599⟩
private def errOf {α : Type} : Except UCode α → Option UCode
  | .error e => some e
  | .ok _ => none

#guard errOf (reverseClaim method udpActive (runtime 1450) udpRespExpired [udpClientEp]).1 ==
  some .deadlineExceeded
#guard errOf (reverseClaim method udpActive (runtime 1450)
    { udpRespExpired with status := some (17 : Int32) } [udpClientEp]).1 == some .outOfRange
#guard errOf (reverseClaim method udpActive (runtime 1100)
    { udpResp with status := some (-1 : Int32) } []).1 == some .outOfRange
#guard errOf (reverseClaim method {} (runtime 1100)
    { udpResp with status := some (17 : Int32) } []).1 == some .notFound
#guard errOf (reverseClaim method udpActive (runtime 1600)
    { udpResp with status := some (17 : Int32) } [udpClientEp]).1 == some .notFound
end UPProtocol.Transport.SomeIp.CIHeldP105

/-! #### P106 (Wave 0A v2 behavioural pin) pins `Execution.Discovery.retryScope` d=0 and d=1 (via
`reconcile` on a mismatched token). Hand-written with the `Search` fixtures of
`UPProtocol/Examples/Execution.lean:520-560`: an aborted scope is recorded once per call, queued
for one refetch and counted per (child, pattern); a reply for a different sync token refuses
with `InvalidArgument` through `retryScope`. Added after the Wave 0A v2 dynamic execution map
found no v1 pin executing this target. -/
namespace UPProtocol.Execution.Examples.Search.CIHeldP106
open Discovery
private def topic : Uri := ⟨"b", 7, 1, 1, 32768⟩
private def here : Host := ⟨"b", by decide⟩
private def above : Host := ⟨"root", by decide⟩
private def site : Site := { host := here, parent := some above }
private def db : Registry := { site }
private def sync := beginSync db 7 ⟨"leaf", by decide⟩ topic
#guard
  let once := retryScope sync db .aborted
  let twice := retryScope sync once .aborted
  once.errors == [.aborted] && once.refetch == [(sync.child, sync.pattern)] &&
    once.aborts sync.child sync.pattern == 1 && twice.aborts sync.child sync.pattern == 2 &&
    twice.refetch.length == 1 && twice.errors == [.aborted, .aborted]
#guard
  let other := reconcile sync 8 db (.failure { sync with requestId := 99 } .unavailable false)
  other.errors == [.invalidArgument] && other.refetch == [(sync.child, sync.pattern)]
end UPProtocol.Execution.Examples.Search.CIHeldP106

/-! #### P107 (Wave 0A v2 behavioural pin) pins `Execution.Discovery.Entry.writerOutranks` d=0
(hand-written; `dsn~discovery-recursive-merge-precedence~3`): strict provenance rank first, then
lower `branchPriority`, then lower `writer`; the relation is irreflexive. Added after the Wave
0A v2 dynamic execution map found no v1 pin executing this target. -/
namespace UPProtocol.Execution.Examples.Search.CIHeldP107
open Discovery
private def topic : Uri := ⟨"b", 7, 1, 1, 32768⟩
private def e (p : Provenance) (bp w : Nat) : Entry :=
  fromParent 0 0 0 (.service topic) p 0 bp none w
#guard (e .localAuth 0 0).writerOutranks (e .parentCached 0 0) &&
  !(e .parentCached 0 0).writerOutranks (e .localAuth 0 0)
#guard (e .parentCached 1 0).writerOutranks (e .parentCached 2 0) &&
  !(e .parentCached 2 0).writerOutranks (e .parentCached 1 0)
#guard (e .parentCached 1 3).writerOutranks (e .parentCached 1 4) &&
  !(e .parentCached 1 4).writerOutranks (e .parentCached 1 3) &&
  !(e .parentCached 1 3).writerOutranks (e .parentCached 1 3)
end UPProtocol.Execution.Examples.Search.CIHeldP107

/-! #### P108 (Wave 0A v2 behavioural pin) pins `Execution.Subscription.retry` d=1 and
`Execution.Subscription.decisionTime` d=0/d=1 (hand-written; `delayed` fixture of
`UPProtocol/Examples/Execution.lean:337`): v4 decides at the due time, v3 one millisecond later;
a queued start retries as a fresh call that supersedes the expired attempt; an unknown id or a
call that is not queued is left alone. Added after the Wave 0A v2 dynamic execution map (v1 pins
P048/P052 not observed executing these targets). -/
namespace UPProtocol.Execution.Subscription.CIHeldP108
private def delayed : List Event := [.join 1 {}, .tick 300001, .timer 0, .queue 0]
#guard (run {} [.join 1 {}]).calls.map (decisionTime {}) == [300000] &&
  (run {} [.join 1 {}]).calls.map (decisionTime { version := .v3 }) == [300001]
#guard
  let r := run {} (delayed ++ [.retry 0])
  r.next == 2 && r.calls.map Call.id == [1] && r.supersededStarts.length == 1 &&
    (run {} delayed).calls.map Call.id == [0]
#guard (run {} (delayed ++ [.retry 7])).next == 1 &&
  (run {} [.join 1 {}, .retry 0]).next == 1
end UPProtocol.Execution.Subscription.CIHeldP108

/-! #### P109 (Wave 0A v2 behavioural pin) pins `Wires.Rpc.Packet.outer` d=0 (hand-written): an
absent outer status reads as `0`; a present raw status keeps its signed value without narrowing
(`17`, `-1`). Added after the Wave 0A v2 dynamic execution map found no v1 pin executing this
target. -/
namespace UPProtocol.Wires.Rpc.CIHeldP109
private def pkt (s : Option Int32) : Packet := ⟨[], ⟨"", 1, 1, 1, 1⟩, s, 0, true⟩
#guard (pkt none).outer == 0 && (pkt (some 17)).outer == 17 && (pkt (some (-1))).outer == -1
end UPProtocol.Wires.Rpc.CIHeldP109

/-! ## Surviving-mutant guards on held or governed declarations -/

/-! ### SRW-037 (M2, impact Medium): `UPProtocol.Transport.Classic.allPathWildcard`. Mutant at
`UPProtocol/Spec/Transport/Classic.lean:501` replaces `&& u.major == 255` with ``. Guard
SHA-256 `5bc0d59af247f8521e1c50b9dea5b6c7118f70c7ab4490a98a9030ccccd5bb53` from
WAVE0C-ADDENDUM-LEDGER.json:CI-GRD-SRW-037; imports hoisted; namespace X -> X.CISRW037;
lines over 100 columns reflowed at token boundaries. -/
namespace UPProtocol.Transport.Classic.CISRW037
#guard (show Bool from
  !allPathWildcard ⟨"a",65535,65535,1,65535⟩)
end UPProtocol.Transport.Classic.CISRW037

/-! ### SRW-044 (M2, impact Medium): `UPProtocol.Transport.Uri.render`. Mutant at
`UPProtocol/Spec/Transport/Message.lean:146` replaces `u.authority.isEmpty then ""` with
`u.authority.isEmpty then "//"`. Guard SHA-256
`663d5bb38e0db6d5913cde745032b96f3c6f0530385b4232a205856bf27e6847` from WAVE0C-ADDENDUM-
LEDGER.json:CI-GRD-SRW-044; imports hoisted; namespace X -> X.CISRW044; lines over 100
columns reflowed at token boundaries. -/
namespace UPProtocol.Transport.CISRW044
#guard (show Bool from
  Uri.render ⟨"",7,1,1,32769⟩ == "/7/1/1/8001")
end UPProtocol.Transport.CISRW044

/-! ### SRW-058 (M2, impact Low): `UPProtocol.Transport.SomeIp.ingest`. Mutant at
`UPProtocol/Spec/Transport/Translator.lean:482` replaces `| .withheld => s` with `|
.withheld => refused .framing`. Guard SHA-256
`663f61c556f6ec03430ad6179f44ae4133bb4a6be91538ea574e0ee97157d0d3` from WAVE0C-ADDENDUM-
LEDGER.json:CI-GRD-SRW-058; imports hoisted; namespace X -> X.CISRW058; lines over 100
columns reflowed at token boundaries. -/
namespace UPProtocol.Transport.SomeIp.CISRW058
#guard (show Bool from
  let m : Message := { id := ⟨0x7000,0x8000000000000000⟩, kind := .publish,
                       source := ⟨"a",7,1,1,32769⟩ }
  let c : Contract := { server := ⟨"a",10⟩, address := m.source, kind := .publish }
  let r : Runtime := { now := 1, ctx := { server := c.server, remote := ⟨"a",20⟩ } }
  let s : Service := { classic := { config := { mapping := .cloudEvents } }, mechanism := .pull,
                       bound := 4 }
  (ingest c s r [0,7] true).cache.counts.isEmpty)
end UPProtocol.Transport.SomeIp.CISRW058

/-! ### SRW-061 (M3, impact Medium): `UPProtocol.Execution.Streamer.limitsUnder`. Mutant at
`UPProtocol/Spec/Execution/Carrier.lean:353` replaces `f.payload.size > r.maxPayload` with
`f.payload.size ≥ r.maxPayload`. Guard SHA-256
`6a8880fea0972b97b6cb5ae4e8fd0d97e39321fa7018eed2a31beffce394191d` from WAVE0C-ADDENDUM-
LEDGER.json:CI-GRD-SRW-061; imports hoisted; wrapped in namespace
UPProtocolCI.Pins.Held.SRW061; lines over 100 columns reflowed at token boundaries. -/
namespace UPProtocolCI.Pins.Held.SRW061
open UPProtocol.Execution UPProtocol.Execution.Streamer in
#guard (show Bool from
  let k : Uri := ⟨"b", 7, 1, 1, 32768⟩
  let r : Route := { id := 1, source := k }
  let f : Frame := { id := ⟨28672, 9223372036854775808⟩, kind := .publish, source := k }
  (limitsUnder r.semantics {r with maxPayload := 1} {f with payload := .serialized 1 [42]}).isNone)
end UPProtocolCI.Pins.Held.SRW061

/-! ### SRW-076 (M3, impact Medium): `UPProtocol.Execution.Rpc.requestFailure`. Mutant at
`UPProtocol/Spec/Execution/Rpc.lean:708` replaces `now > r.start + r.ttl` with `now ≥
r.start + r.ttl`. Guard SHA-256
`8a48086cb37d810b538a9186404aeb80afe70d0a34b95644c87e187a95c04845` from WAVE0C-ADDENDUM-
LEDGER.json:CI-GRD-SRW-076; imports hoisted; wrapped in namespace
UPProtocolCI.Pins.Held.SRW076; lines over 100 columns reflowed at token boundaries. -/
namespace UPProtocolCI.Pins.Held.SRW076
open UPProtocol.Execution UPProtocol.Execution.Rpc in
#guard (show Bool from
  let m : Uri := ⟨"b",7,1,1,1⟩
  let u : Uri := ⟨"a",1,1,1,0⟩
  let r : Request := ⟨1,10,m,u,5,.cs4,some [],false,false⟩
  (requestFailure r 15 ⟨r,15,⟨true,true,true,true⟩,.plain,false,true,.unchecked,true⟩).isNone)
end UPProtocolCI.Pins.Held.SRW076

/-! ### SRW-136 (M5, impact MEDIUM): `UPProtocol.Transport.Classic.signed`. Mutant at
`UPProtocol/Spec/Transport/Bindings.lean:431` replaces `!signedDecimalText s then .error
.invalidArgument` with `!signedDecimalText s then .error .outOfRange`. Guard SHA-256
`5df3e1ad2e89106c8abda52f5995ec707c8997e0148002040b5d9a9dd0df391d` from M5-RESULTS.json;
imports hoisted; wrapped in namespace UPProtocolCI.Pins.Held.SRW136; lines over 100 columns
reflowed at token boundaries. -/
namespace UPProtocolCI.Pins.Held.SRW136
open UPProtocol UPProtocol.Transport

#guard (
  let p : Classic.TextParser := ⟨fun _ => none, fun _ => none, fun _ => none, String.toNat?,
                                 String.toInt?⟩
  match Classic.signed p "x" with
  | .error .invalidArgument => true
  | _ => false)
end UPProtocolCI.Pins.Held.SRW136

/-! ### SRW-149 (M5, impact HIGH): `UPProtocol.Transport.Classic.arrive`. Mutant at
`UPProtocol/Spec/Transport/Classic.lean:561` replaces `s.fifo ++ [pdu]` with `[pdu] ++
s.fifo`. Guard SHA-256 `7aad80743569887802c050ccba6d18a7e874dcb750ae3a866091278134ed3f0e`
from M5-RESULTS.json; imports hoisted; wrapped in namespace UPProtocolCI.Pins.Held.SRW149;
lines over 100 columns reflowed at token boundaries. -/
namespace UPProtocolCI.Pins.Held.SRW149
open UPProtocol UPProtocol.Transport

#guard (
  let u : Uri := ⟨"host", 1, 1, 1, 32768⟩
  let m : Message := { id := ⟨0x7000, 0x8000000000000000⟩, kind := .publish, source := u }
  let a : Classic.Service := {config := {mapping := .mqttLocal}, fifo := [some m]}
  let n := {m with id := ⟨0x7000, 0x8000000000000001⟩}
  (Classic.arrive a (some n) 0).fifo == [some m, some n])
end UPProtocolCI.Pins.Held.SRW149

/-! ### SRW-170 (M6, impact MEDIUM): `UPProtocol.Profile.Transport.Owned.completeReturn`. Mutant at
`UPProtocol/Spec/Profile/Transport/Owned.lean:229` replaces `id ≥ s.arena.next` with `id >
s.arena.next`. Guard SHA-256
`ec163090e5b0da98e4c22f8b19ae03c4a6203eafbf4d1f3750d81f204f2ee656` from M6-RESULTS.json;
imports hoisted; namespace X -> X.CISRW170; lines over 100 columns reflowed at token
boundaries. -/
namespace UPProtocol.Profile.Transport.Owned.CISRW170
open UPProtocol.Transport
open UPProtocol.Transport.Owned
open UPProtocol.Profile.Transport.Routes

private def m6Route : Route :=
  { number := 10, source := ⟨"device1", 0x3BA, 1, 3, 0x9876⟩, storage := .owned,
    encoding := 1, maxBytes := 32, slots := 1, fixed := true }
private def m6Arena : Option BudgetedArena := do
  let ph ← admitProfileRoute .bidirectional m6Route { storage := .owned, backingBytes := 64 }
  (initBudgeted ph { senderLimit := 1, receiverLimit := 1, returnLimit := 1, workLimit := 1,
                     senderBackingBytes := 32 }).toOption
private def m6Observed : Bool :=
  m6Arena.any fun s =>
    match completeReturn s s.arena.next with
    | .error (.transportError .failedPrecondition) => true
    | _ => false
#guard m6Observed

end UPProtocol.Profile.Transport.Owned.CISRW170

/-! ### SRW-200 (M7, impact MEDIUM): `UPProtocol.Safety.evidenceGap`. Mutant at
`UPProtocol/Spec/Safety/Startup.lean:894` replaces `some .record` with `some .reachability`.
Guard SHA-256 `0055aad73c52474153800640b1d67a583cb7ba5bda21a7fb425f65d6cb100823` from
M7-RESULTS.json; imports hoisted; namespace X -> X.CISRW200; lines over 100 columns reflowed
at token boundaries. -/
namespace UPProtocol.Safety.M7_200.CISRW200
private def cfg : Setup :=
  { mode := .enforce, routes := [], evidence := {}, capacity := 1, provider := 1,
    utcNs := some 1, releaseDay := 1, contract := .part 1 1,
    check := ⟨1, .part 1 1, true⟩, placed := true }
#guard (evidenceGap cfg { scope := .route 3, guarantee := .cleanup, state := .established })
    == some .record
end UPProtocol.Safety.M7_200.CISRW200

/-! ### SRW-206 (M7, impact MEDIUM): `UPProtocol.Safety.checkChannel`. Mutant at
`UPProtocol/Spec/Safety/ProtectedTopic.lean:143` replaces `.error .formatsNotOriginatable`
with `.error .invalidSourceEndpoint`. Guard SHA-256
`df446dad4a2d2a927500b63b9ddcd0138aff719a89081581b54040dce4ab93fb` from M7-RESULTS.json;
imports hoisted; namespace X -> X.CISRW206; lines over 100 columns reflowed at token
boundaries. -/
namespace UPProtocol.Safety.M7_206.CISRW206
private def ch : Channel :=
  { source := ⟨"node", 1, 1, 1, 0x8001⟩, resource := 0x8001, locality := .explicitNone,
    peer := .explicitNone, dataId := 7, maxInner := 8, maxMetadataBytes := 1,
    formats := ⟨0xf001, 0xf002, 0xf003, [], true⟩, increasing := true, limit := 1 }
#guard (match checkChannel { ch with formats := { ch.formats with agreed := false } } with
        | .error .formatsNotOriginatable => true | _ => false) == true
end UPProtocol.Safety.M7_206.CISRW206

/-! ### SRW-263 (M9, impact LOW): `UPProtocol.Execution.Subscription.wireSends`. Mutant at
`UPProtocol/Spec/Execution/Subscription.lean:1120` replaces `| .transmitted id _ => some id`
with `| .sent c => some c.id`. Guard SHA-256
`fc3146eb1172e9d1127100fd48734ba21cc18fd800d6b2af7c2bc1af6d76a8de` from M9-RESULTS.json;
imports hoisted; namespace X -> X.CISRW263; lines over 100 columns reflowed at token
boundaries. -/
namespace UPProtocol.Execution.Subscription.M9_263.CISRW263
private def rel0 : Relay := ⟨⟨"a", 0, 1, 4, 0⟩, ⟨"b", 0, 1, 4, 1⟩, 300000, []⟩
private def stWire : State := { log := [.transmitted 7 rel0] }
#guard (wireSends stWire) == [7]
end UPProtocol.Execution.Subscription.M9_263.CISRW263

/-! ### SRW-270 (M9, impact HIGH): `UPProtocol.Execution.Subscription.step`. Mutant at
`UPProtocol/Spec/Execution/Subscription.lean:1026` replaces `| .tick n => advance p s (max n
s.now)` with `| .tick n => advance p s n`. Guard SHA-256
`85711923dd1b6194b14fceeca0758945dc0f8bd7645fc54bc7974daeec5bffad` from M9-RESULTS.json;
imports hoisted; namespace X -> X.CISRW270; lines over 100 columns reflowed at token
boundaries. -/
namespace UPProtocol.Execution.Subscription.M9_270.CISRW270
#guard ((step ({} : Policy) { now := 10 } (.tick 5)).now) == 10
end UPProtocol.Execution.Subscription.M9_270.CISRW270
