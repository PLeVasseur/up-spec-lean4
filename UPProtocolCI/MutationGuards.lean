import UPProtocol.Spec.Basics.Status
import UPProtocol.Spec.Execution.Discovery
import UPProtocol.Spec.Execution.Rpc
import UPProtocol.Spec.Execution.Subscription
import UPProtocol.Spec.Profile.Execution.Rpc
import UPProtocol.Spec.Profile.Wires.Native
import UPProtocol.Spec.Profile.Wires.Sender
import UPProtocol.Spec.Safety.Isolation
import UPProtocol.Spec.Safety.Startup
import UPProtocol.Spec.Safety.StrictMode
import UPProtocol.Spec.Transport.Bindings
import UPProtocol.Spec.Transport.Classic
import UPProtocol.Spec.Transport.Correlation
import UPProtocol.Spec.Transport.Message
import UPProtocol.Spec.Transport.Owned
import UPProtocol.Spec.Transport.Routes
import UPProtocol.Spec.Transport.SomeIp
import UPProtocol.Spec.Transport.Translator
import UPProtocol.Spec.Wires.Lease
import UPProtocol.Spec.Wires.Serialized
import UPProtocol.Spec.Wires.Window

/-!
# UPProtocolCI.MutationGuards

Regression guards for mutations outside the protected declarations.
The excluded route-limits case remains outside this suite.

Apply each edit separately to the specification at
`7dc6a17dc39aadb85cccba660d90d0b6353d560f` (`7dc6a17`). Paths, line numbers
and quoted source refer to that revision unless explicitly marked otherwise.
Use `git show 7dc6a17:<path>` to inspect the original file. The guards below
use the current module layout.
-/

/-! ### `UPProtocol.Transport.Classic.send`
In `UPProtocol/Spec/Transport/Classic.lean:366` replace `some r => .rejected r` with `some r
=> .rejected (if r == .authority then .domain else r)`.
Original guard digest `05e97cd542a3d5d19c9f7f31004601747d84966c1d581bcaecd6dc6588df8fce`.
-/
namespace UPProtocol.Transport.Classic.CISRW034
#guard (show Bool from
  let m : Message := { id := ⟨0x7000,0x8000000000000000⟩, kind := .publish,
                       source := ⟨"a",7,1,1,32769⟩ }
  send { mapping := .cloudEvents, senders := some [] } m == .rejected .authority)
end UPProtocol.Transport.Classic.CISRW034

/-! ### `UPProtocol.Transport.Classic.scan`
In `UPProtocol/Spec/Transport/Classic.lean:426` replace `(found, some m :: rest)` with
`(found, rest)`.
Original guard digest `f125c1aefd98a9de981c20fe6793cbc9fe4eed9de46123d9835c3c679871a79d`.
-/
namespace UPProtocol.Transport.Classic.CISRW036
#guard (show Bool from
  let m : Message := { id := ⟨0x7000,0x8000000000000000⟩, kind := .publish,
                       source := ⟨"a",7,1,1,32769⟩ }
  let p : Pattern := { source := ⟨"b",7,1,1,32769⟩ }
  (scan p none 0 [some m]).2 == [some m])
end UPProtocol.Transport.Classic.CISRW036

/-! ### `UPProtocol.Transport.Classic.receive`
In `UPProtocol/Spec/Transport/Classic.lean:568` replace `m.elim (.error .notFound)` with
`m.elim (.error .unavailable)`.
Original guard digest `8885781a38c8f723681944ba835e87b5f4534e6ef63e6de97a2923d9c54f13fa`.
-/
namespace UPProtocol.Transport.Classic.CISRW039
#guard (show Bool from
  let m : Message := { id := ⟨0x7000,0x8000000000000000⟩, kind := .publish,
                       source := ⟨"a",7,1,1,32769⟩ }
  let s : Service := { config := { mapping := .cloudEvents } }
  match (receive s { source := m.source } 0).1 with
  | .error .notFound => true
  | _ => false)
end UPProtocol.Transport.Classic.CISRW039

/-! ### `UPProtocol.Transport.SomeIp.dropPrivate`
In `UPProtocol/Spec/Transport/Correlation.lean:605` replace `count a .requestNotDelivered`
with `count a .answerNotDelivered`.
Original guard digest `138f9c878271395660c4b431a3a4a9f84a1229105e2c61b12de6e899decdc06d`.
-/
namespace UPProtocol.Transport.SomeIp.CISRW043
#guard (show Bool from
  let c : Contract := { server := ⟨"s",10⟩, address := ⟨"s",7,2,1,3⟩, boundary := .cycle }
  let q : Message := { id := ⟨0x7000,0x8000000000000000⟩, kind := .request,
                       source := ⟨"a",5,1,1,0⟩, sink := some c.address, priority := .cs4,
                           ttl := some 500 }
  let w : Wire := { service := 7, resource := 3, client := 1, session := 2, major := 1, kind := 0 }
  let k := Key.incoming ⟨⟨"a",20⟩,c.server,1,2⟩
  let d : Draft := ⟨k,4,q,w,none,c⟩
  (dropPrivate { pending := [d] } 4).counts == [.requestNotDelivered])
end UPProtocol.Transport.SomeIp.CISRW043

/-! ### `UPProtocol.Transport.Owned.allocate`
In `UPProtocol/Spec/Transport/Owned.lean:74` delete `!a.port.closed &&`.
Original guard digest `18ceda3113c1899b8dc0f81253939ac334a860a8dde06594da1bb37377f38f96`.
-/
namespace UPProtocol.Transport.Owned.CISRW045
#guard (show Bool from
  let m : Message := { id := ⟨0x7000,0x8000000000000000⟩, kind := .publish,
                       source := ⟨"a",7,1,1,32769⟩ }
  let r : Route := { number := 1, source := m.source, storage := .owned }
  let h := admitRoute r { storage := .owned }
  h.any (fun x => (allocate x { port := { closed := true } } m).isNone))
end UPProtocol.Transport.Owned.CISRW045

/-! ### `UPProtocol.Transport.Sample.write`
In `UPProtocol/Spec/Transport/Routes.lean:412` delete `|| origin == .binding`.
Original guard digest `d41c37f0b91b79b3b610e368f85801d28310b86759da4617aa37710b4caf36fc`.
-/
namespace UPProtocol.Transport.CISRW051
#guard (show Bool from
  let m : Message := { id := ⟨0x7000,0x8000000000000000⟩, kind := .publish,
                       source := ⟨"a",7,1,1,32769⟩ }
  (Sample.write { message := m } m .binding).isNone)
end UPProtocol.Transport.CISRW051

/-! ### `UPProtocol.Transport.SomeIp.wireDomain`
In `UPProtocol/Spec/Transport/SomeIp.lean:70` replace `x ≤ 0xFFFD` with `x ≤ 0xFFFE`.
Original guard digest `8a77fc3b57fcdac78eee6a7edbf12a087975121d67d7b9b407c500294504498b`.
-/
namespace UPProtocol.Transport.SomeIp.CISRW052
#guard (show Bool from
  !wireDomain .service 0xFFFE)
end UPProtocol.Transport.SomeIp.CISRW052

/-! ### `UPProtocol.Transport.SomeIp.DeliveryContext.recipients`
In `UPProtocol/Spec/Transport/Translator.lean:347` replace `·.authority == authority` with
`·.authority != authority`.
Original guard digest `ecb99b086cef3f2ee8e51c6967a856838cd06111f065a30d7d458273d65bac39`.
-/
namespace UPProtocol.Transport.SomeIp.CISRW056
#guard (show Bool from
  let a : Uri := ⟨"a",5,1,1,0⟩
  let b : Uri := ⟨"b",5,1,1,0⟩
  DeliveryContext.recipients [a,b] (.selected "a" [⟨"a",20⟩]) == [a])
end UPProtocol.Transport.SomeIp.CISRW056

/-! ### `UPProtocol.Safety.rank`
In `UPProtocol/Spec/Safety/Isolation.lean:38` replace `def rank : Option Level → Nat | none =>
0` with `def rank : Option Level → Nat | none => 1`.
Original guard digest `6ecedaee5a17f7719ca17009bd00b1b79d606e524b0e392563f04f9abc0b6046`.
-/
namespace UPProtocolCI.MutationGuards.SRW109
open UPProtocol.Safety
#guard (show Bool from
  rank none == 0)
end UPProtocolCI.MutationGuards.SRW109

/-! ### `UPProtocol.Safety.ScopeField.ambiguousValue`
In `UPProtocol/Spec/Safety/Startup.lean:1068` replace
`def ScopeField.ambiguousValue {α : Type} : ScopeField α → Bool
  | .ambiguous => true
  | _ => false` with
`def ScopeField.ambiguousValue {α : Type} : ScopeField α → Bool
  | .ambiguous | .missing => true
  | .verbatim _ => false`.
Original guard digest `d1b63b26b71ab87895086fbfda0055935f1be2a377d37f7191d5b7eedc956ebb`.
-/
namespace UPProtocolCI.MutationGuards.SRW114
open UPProtocol.Safety
#guard (show Bool from
  !(ScopeField.ambiguousValue (ScopeField.missing : ScopeField Nat)))
end UPProtocolCI.MutationGuards.SRW114

/-! ### `UPProtocol.Transport.Classic.required`
In `UPProtocol/Spec/Transport/Bindings.lean:329` replace `none => .error .invalidArgument`
with `none => .error .notFound`.
Original guard digest `d135dd52f4fe3c2dd07107c130eac8ce8a5b8dda62d41dc23d9be59b1ce15d9f`.
-/
namespace UPProtocolCI.MutationGuards.SRW121
open UPProtocol UPProtocol.Transport

#guard (
  match Classic.required (none : Option Nat) with
  | .error .invalidArgument => true
  | _ => false)
end UPProtocolCI.MutationGuards.SRW121

/-! ### `UPProtocol.Transport.makeId`
In `UPProtocol/Spec/Transport/Message.lean:55` replace `nonce < 2^62` with `nonce ≤ 2^62`.
Original guard digest `9829836d7c99bf2fe7abb43e4e7cb74d67e50b3d25713049e4421347257cd32d`.
-/
namespace UPProtocolCI.MutationGuards.SRW129
open UPProtocol UPProtocol.Transport

#guard (
  (makeId 0 (2^62)).isNone)
end UPProtocolCI.MutationGuards.SRW129

/-! ### `UPProtocol.Transport.Classic.cloud`
In `UPProtocol/Spec/Transport/Bindings.lean:206` replace `!m.valid then .error
.invalidArgument` with `!m.valid then .error .outOfRange`.
Original guard digest `cc8945de902ff81a24d98b4ed8c65dfad0895dbfe226d5939521304ade64986e`.
-/
namespace UPProtocolCI.MutationGuards.SRW135
open UPProtocol UPProtocol.Transport

#guard (
  let u : Uri := ⟨"host", 1, 1, 1, 32768⟩
  let m : Message := { id := ⟨0x7000, 0x8000000000000000⟩, kind := .publish, source := u }
  match Classic.cloud {m with kind := .unspecified} with
  | .error .invalidArgument => true
  | _ => false)
end UPProtocolCI.MutationGuards.SRW135

/-! ### `UPProtocol.Profile.Execution.Rpc.checkedRow`
In `UPProtocol/Spec/Profile/Execution/Rpc.lean:536` replace `.unprotected => .unprotected`
with `.unprotected => .refused .wireCorrupt`.
Original guard digest `bdb8bb6fc093ba473a4c1aac6125719b3f9d42585668ea68e0f3ea156128d37d`.
-/
namespace UPProtocol.Profile.Execution.Rpc.CISRW152
open UPProtocol.Execution
open UPProtocol.Execution.Rpc
open UPProtocol.Wires.E2E
open UPProtocol.Wires
open UPProtocol.Profile.Wires.Native (ProfileContext legalAccessOK recordChecks pathChecks)

private def m6Src : Uri := ⟨"a", 5, 1, 1, 0⟩
private def m6Method : Uri := ⟨"b", 7, 1, 1, 1⟩
private def m6Req : Request := ⟨0, 0, m6Method, m6Src, 10, .cs4, none, true, false⟩
private def m6Resp : Response := ⟨1, 0, m6Method, m6Src, 10, .cs4, some 0, none, none⟩
private def m6Ev : ArrivalEvidence := { response := m6Resp, responseCreatedAt := 0, outer := none }
private def m6Slot : ProfileSlot := { tenure := 1, wallNow := 1, request := some m6Req,
                                      sent := true }
private def m6Observed : Bool :=
  checkedRow m6Req ⟨0,m6Resp,.absent,some 0,some 1⟩ .unchecked == .unprotected
#guard m6Observed

end UPProtocol.Profile.Execution.Rpc.CISRW152

/-! ### `UPProtocol.Profile.Execution.Rpc.responseCheck`
In `UPProtocol/Spec/Profile/Execution/Rpc.lean:1017` replace `none => .refused .wireCorrupt`
with `none => .terminal`.
Original guard digest `5c092851643212f1405359e48b350b5c9f12dbf91b3e4846b85140f47a606c65`.
-/
namespace UPProtocol.Profile.Execution.Rpc.CISRW154
open UPProtocol.Execution
open UPProtocol.Execution.Rpc
open UPProtocol.Wires.E2E
open UPProtocol.Wires
open UPProtocol.Profile.Wires.Native (ProfileContext legalAccessOK recordChecks pathChecks)

private def m6Src : Uri := ⟨"a", 5, 1, 1, 0⟩
private def m6Method : Uri := ⟨"b", 7, 1, 1, 1⟩
private def m6Req : Request := ⟨0, 0, m6Method, m6Src, 10, .cs4, none, true, false⟩
private def m6Resp : Response := ⟨1, 0, m6Method, m6Src, 10, .cs4, some 0, none, none⟩
private def m6Ev : ArrivalEvidence := { response := m6Resp, responseCreatedAt := 0, outer := none }
private def m6Slot : ProfileSlot := { tenure := 1, wallNow := 1, request := some m6Req,
                                      sent := true }
private def m6Observed : Bool :=
  responseCheck m6Slot m6Req m6Ev (some 1) == .refused .wireCorrupt
#guard m6Observed

end UPProtocol.Profile.Execution.Rpc.CISRW154

/-! ### `UPProtocol.Profile.Execution.Rpc.driveAbandoned`
In `UPProtocol/Spec/Profile/Execution/Rpc.lean:1130` replace `leaseHeld := false` with
`leaseHeld := true`.
Original guard digest `1aca21714aedace35c16734b82d22b3574a5d70a8bbaa4b5052ebf06e72ae70d`.
-/
namespace UPProtocol.Profile.Execution.Rpc.CISRW155
open UPProtocol.Execution
open UPProtocol.Execution.Rpc
open UPProtocol.Wires.E2E
open UPProtocol.Wires
open UPProtocol.Profile.Wires.Native (ProfileContext legalAccessOK recordChecks pathChecks)

private def m6Observed : Bool :=
  !(driveAbandoned { tenure := 1, wallNow := 1 } .dropLease).leaseHeld
#guard m6Observed

end UPProtocol.Profile.Execution.Rpc.CISRW155

/-! ### `UPProtocol.Profile.Wires.Native.inspectImage`
In `UPProtocol/Spec/Profile/Wires/Native.lean:949` replace `profileReject a.route .writer`
with `profileReject a.route .storage`.
Original guard digest `4b94a9cf42aef64f44d2ea02d89d5f70df4937d7166ec98283aff8c63e8650f3`.
-/
namespace UPProtocol.Profile.Wires.Native.CISRW165
open UPProtocol.Wires
open UPProtocol.Wires.E2E
open UPProtocol.Wires.Replay
open UPProtocol.Wires.Native
open UPProtocol.Profile.Wires.Rpc

private def m6Ident : Identity := ⟨"Demo", 8, 8, .scalar .u64 1 8, "abi", true⟩
private def m6Agr : Agreement :=
  ⟨"demo", m6Ident, m6Ident, 0xf0e2, none, 1, ⟨some 0xf0e2, []⟩, .copy 1024 64 true true, none,
   none⟩
private def m6Ctx : ProfileContext :=
  { record := ⟨profileName, 0xf0e2, none⟩, domain := .rustOnly,
    ports := ⟨2, some 2, 2, some .oneWay, false⟩, addressLimit := 2^64,
    serviceLevelKnown := true, peerWriter := some ⟨m6Ident, 1, none⟩ }
private def m6Frame : Frame :=
  ⟨⟨List.replicate 8 0, ⟨"pub",1,1,1,1⟩, none, 0xf0e2, true⟩, 64, 64,
    some ⟨m6Ident,1,none⟩, 1, 8, true, .owned⟩
private def m6Observed : Bool :=
  (acquireCopy m6Ctx .plain m6Agr m6Frame).any fun x =>
    match (inspectImage m6Ctx .plain m6Agr x none).outcome with
    | .error .writer => true
    | _ => false
#guard m6Observed

end UPProtocol.Profile.Wires.Native.CISRW165

/-! ### `UPProtocol.Profile.Wires.Sender.openBoundResponder`
In `UPProtocol/Spec/Profile/Wires/Sender.lean:214` replace `suppliedID.any (· ≠ expected)`
with `suppliedID.any (· = expected)`.
Original guard digest `fa701215d64ec22c3aa6368d210d20f3abc4177e8a8790b8dacb47b9fa9d8532`.
-/
namespace UPProtocol.Profile.Wires.Sender.CISRW166
open UPProtocol.Wires
open UPProtocol.Wires.E2E

private def m6Server : RawSource := ⟨"service",1,1,1,1⟩
private def m6Role : SendingRole :=
  ⟨"service",⟨.response,1,none,.explicitNone⟩,m6Server,.unconfigured⟩
private def m6Observed : Bool :=
  (deriveID m6Role.key m6Role.sender).any fun id =>
    (openBoundResponder m6Role (some id)).isOk
#guard m6Observed

end UPProtocol.Profile.Wires.Sender.CISRW166

/-! ### `UPProtocol.Profile.Execution.Rpc.applyReport`
In `UPProtocol/Spec/Profile/Execution/Rpc.lean:828` replace `p.incarnation ≤
ended.incarnation` with `p.incarnation < ended.incarnation`.
Original guard digest `2fc14e38fe984626ac533c1ec896cbc4686b2b56e480ebf782128fbe540245e8`.
-/
namespace UPProtocol.Profile.Execution.Rpc.CISRW167
open UPProtocol.Execution
open UPProtocol.Execution.Rpc
open UPProtocol.Wires.E2E
open UPProtocol.Wires
open UPProtocol.Profile.Wires.Native (ProfileContext legalAccessOK recordChecks pathChecks)

private def m6Src : Uri := ⟨"a", 5, 1, 1, 0⟩
private def m6Method : Uri := ⟨"b", 7, 1, 1, 1⟩
private def m6Req : Request := ⟨0, 0, m6Method, m6Src, 10, .cs4, none, true, false⟩
private def m6Resp : Response := ⟨1, 0, m6Method, m6Src, 10, .cs4, some 0, none, none⟩
private def m6Ev : ArrivalEvidence := { response := m6Resp, responseCreatedAt := 0, outer := none }
private def m6Slot : ProfileSlot := { tenure := 1, wallNow := 1, request := some m6Req,
                                      sent := true }
private def m6Observed : Bool :=
  let p : PeerTie := ⟨m6Method, 4⟩
  (applyReport { m6Slot with expectedPeer := some p } (some 2) (.restart p)).localFailure
      == some .peerLost
#guard m6Observed

end UPProtocol.Profile.Execution.Rpc.CISRW167

/-! ### `UPProtocol.Safety.operationBound`
In `UPProtocol/Spec/Safety/Startup.lean:858` replace `.part .. => false` with `.part .. =>
true`.
Original guard digest `c4b1974c4bed052f8297b64a2f42aa1a3a26db2ea899e1767ec70ac407f4ee99`.
-/
namespace UPProtocol.Safety.M7_186.CISRW186
private def cfg : Setup :=
  { mode := .enforce, routes := [], evidence := {}, capacity := 1, provider := 1,
    utcNs := some 1, releaseDay := 1, contract := .part 1 1,
    check := ⟨1, .part 1 1, true⟩, placed := true }
private def opRow : OperationEvidence :=
  ⟨.part 1 1, .supported, .part 2 1, .route 3, .cleanup, 4, 5⟩
private def decl : GuaranteeDecl :=
  { scope := .route 3, guarantee := .cleanup, state := .established,
    configuration := some (.part 1 1), evidence := some (.part 2 1) }
#guard (operationBound { cfg with operations := [opRow] } decl 4 5) == false
end UPProtocol.Safety.M7_186.CISRW186

/-! ### `UPProtocol.Safety.ScopeField.missingValue`
In `UPProtocol/Spec/Safety/Startup.lean:1076` replace `.ambiguous => false` with `.ambiguous
=> true`.
Original guard digest `822e947bccf646015fb076b43d3426d02e7877e7b121a36ccc6f2cad32b26a9b`.
-/
namespace UPProtocol.Safety.M7_187.CISRW187
#guard (ScopeField.missingValue (fun (n : Nat) => n == 0) .ambiguous) == false
end UPProtocol.Safety.M7_187.CISRW187

/-! ### `UPProtocol.Safety.selectMode`
In `UPProtocol/Spec/Safety/StrictMode.lean:117` replace `=> some .enforce` with `=> some
.report`.
Original guard digest `8364340f19e880742b765f153fe380dc0301ecd0e2745261e21a330cd0ae6c8f`.
-/
namespace UPProtocol.Safety.M7_191.CISRW191
#guard ((selectMode false (some .enforce)).map Selection.mode) == some .enforce
end UPProtocol.Safety.M7_191.CISRW191

/-! ### `UPProtocol.Safety.deviationRows`
In `UPProtocol/Spec/Safety/StrictMode.lean:1606` replace `i.failure || affected.isEmpty` with
`i.failure && affected.isEmpty`.
Original guard digest `18905a4cfa79aacbefdf086e688e9a66cfb5993537e334bf8cff08d7a0fa00c0`.
-/
namespace UPProtocol.Safety.M7_195.CISRW195
private def dev : Issue :=
  { source := .part 1 1, id := 1, revision := 1, qualifier := none, failure := false }
#guard (deviationRows [] { issues := [dev] }) == []
end UPProtocol.Safety.M7_195.CISRW195

/-! ### `UPProtocol.Execution.Discovery.Registry.priorAdvertised`
In `UPProtocol/Spec/Execution/Discovery.lean:966` replace `(s.advertised k).any (current now)`
with `!(s.advertised k).isEmpty`.
Original guard digest `5e0ff755def40a3b3a625c5d0fde4ef11839fb308ba0376489ecf2c50d10d379`.
-/
namespace UPProtocol.Execution.Discovery.M9_246.CISRW246
private def hostA : Host := ⟨"a", by decide⟩
private def hostB : Host := ⟨"b", by decide⟩
private def siteA : Site := ⟨hostA, none, id⟩
private def siteChild : Site := ⟨hostA, some hostB, id⟩
private def siteParent : Site := ⟨hostB, none, id⟩
private def topicUri : Uri := ⟨"a", 1, 1, 1, 32768⟩
private def topic0 : Topic := ⟨topicUri, 32768, "t", "m", [], none, 0⟩
private def topic2 : Topic := ⟨topicUri, 32768, "t", "m", [], none, 2⟩
private def svcUriA : Uri := ⟨"a", 1, 1, 1, 0⟩
private def expRow : Row := ⟨1, topic0, 0, some 100, .childReplicated⟩
private def liveRow : Row := ⟨1, topic0, 0, none, .childReplicated⟩
private def regPrior : Registry :=
  { site := siteA, sent := fun _ => some liveRow, advertised := fun _ => [expRow] }
#guard ((Registry.priorAdvertised regPrior 200 topicUri).isNone) == true
end UPProtocol.Execution.Discovery.M9_246.CISRW246

/-! ### `UPProtocol.Execution.Discovery.Registry.reset`
In `UPProtocol/Spec/Execution/Discovery.lean:1036` replace `s.commit now [] keys writes` with
`s.commit now [] keys []`.
Original guard digest `f46348317713265a9268fb991e30326abff8d6b23d5db367688919f93a3e8965`.
-/
namespace UPProtocol.Execution.Discovery.M9_247.CISRW247
private def hostA : Host := ⟨"a", by decide⟩
private def hostB : Host := ⟨"b", by decide⟩
private def siteA : Site := ⟨hostA, none, id⟩
private def siteChild : Site := ⟨hostA, some hostB, id⟩
private def siteParent : Site := ⟨hostB, none, id⟩
private def topicUri : Uri := ⟨"a", 1, 1, 1, 32768⟩
private def topic0 : Topic := ⟨topicUri, 32768, "t", "m", [], none, 0⟩
private def topic2 : Topic := ⟨topicUri, 32768, "t", "m", [], none, 2⟩
private def svcUriA : Uri := ⟨"a", 1, 1, 1, 0⟩
private def childRow : Row := ⟨1, topic0, 0, none, .childReplicated⟩
private def regReset : Registry := { site := siteA, rows := [childRow] }
#guard ((Registry.reset regReset 0).revisions) == [(1, topicUri)]
end UPProtocol.Execution.Discovery.M9_247.CISRW247

/-! ### `UPProtocol.Execution.Rpc.Action.async`
In `UPProtocol/Spec/Execution/Rpc.lean:638` replace `| .peerDeath | .clockFailed => true` with
`| .peerDeath => true`.
Original guard digest `731f198c7b022bf6da4ee3b264f0299f41f8f30e2ae71ed4de1fd92e6669cbaf`.
-/
namespace UPProtocol.Execution.Rpc.M9_249.CISRW249
#guard (Action.async .clockFailed) == true
end UPProtocol.Execution.Rpc.M9_249.CISRW249

/-! ### `UPProtocol.Execution.Subscription.Policy.canonicalCallerUri`
In `UPProtocol/Spec/Execution/Subscription.lean:139` replace
`if key.reply && key.host != "" then some key else none` with
`if key.reply then some key else none`.
Original guard digest `57e9fafe97757c2e2611327b7abf061a5bbb54a59a45e31053a7cf452c569ea3`.
-/
namespace UPProtocol.Execution.Subscription.M9_252.CISRW252
private def polEmpty : Policy := { host := "" }
#guard (Policy.canonicalCallerUri polEmpty ⟨"", 1, 1, 1, 0⟩) == none
end UPProtocol.Execution.Subscription.M9_252.CISRW252

/-! ### `UPProtocol.Execution.Subscription.Event.registration`
In `UPProtocol/Spec/Execution/Subscription.lean:1106` replace
`| .watchUri _ | .unwatchUri _ => true` with `| .watchUri _ => true`.
Original guard digest `5279c7fb1e8fb8d888b342f03c3ea94121e48a956ee88c65a7d757a8894e3c5b`.
-/
namespace UPProtocol.Execution.Subscription.M9_255.CISRW255
#guard (Event.registration (.unwatchUri ⟨"a", 1, 1, 1, 0⟩)) == true
end UPProtocol.Execution.Subscription.M9_255.CISRW255

/-! ### `UPProtocol.Execution.Discovery.agrees`
In `UPProtocol/Spec/Execution/Discovery.lean:520` replace
`e.branchPriority == f.branchPriority && (e.updateSeq != f.updateSeq || e == f)` with
`e.updateSeq != f.updateSeq || e == f`.
Original guard digest `7ec7afba510a326e1e4b4c190761137a22b795ba592d000c670e6105eb5124c2`.
-/
namespace UPProtocol.Execution.Discovery.M9_256.CISRW256
private def hostA : Host := ⟨"a", by decide⟩
private def hostB : Host := ⟨"b", by decide⟩
private def siteA : Site := ⟨hostA, none, id⟩
private def siteChild : Site := ⟨hostA, some hostB, id⟩
private def siteParent : Site := ⟨hostB, none, id⟩
private def topicUri : Uri := ⟨"a", 1, 1, 1, 32768⟩
private def topic0 : Topic := ⟨topicUri, 32768, "t", "m", [], none, 0⟩
private def topic2 : Topic := ⟨topicUri, 32768, "t", "m", [], none, 2⟩
private def svcUriA : Uri := ⟨"a", 1, 1, 1, 0⟩
private def ent1 : Entry := fromParent 0 0 10 (.service svcUriA) .localAuth 1 0 none 1
private def ent2 : Entry := fromParent 0 0 10 (.service svcUriA) .localAuth 2 1 none 1
#guard (agrees ent1 ent2) == false
end UPProtocol.Execution.Discovery.M9_256.CISRW256

/-! ### `UPProtocol.Basics.UStatus.ucode?`
In `UPProtocol/Spec/Basics/Proto.lean:343` replace `if 0 ≤ s.code.toInt then` with
`if 0 < s.code.toInt then`. The branch moved from `UPProtocol.Basics.Proto.UStatus.ucode?` to
`UPProtocol.Basics.UStatus.ucode?` at `UPProtocol/Spec/Basics/Status.lean:45` in v0.11.1.
Original guard digest `dc737f6be5da86de35391f50be0f62657faa99c7829e2a3689d665b1f9ccb86b`.
-/
namespace UPProtocol.CIM1.M1_010.CISRW010
open UPProtocol.Basics
#guard (show Bool from
  decide (UStatus.ucode? {code := 0} = some .ok))
end UPProtocol.CIM1.M1_010.CISRW010

/-! ### `UPProtocol.Wires.Native.prepareRoute`
In `UPProtocol/Spec/Wires/Lease.lean:536` replace `else .error ⟨a.route, a.expected.typeID, .path⟩`
with `else .error ⟨a.route, a.expected.typeID, .layout⟩`.
Original guard digest `94daf4b5f57d2ead27c99eed31566b418a185e2dfc446aacb4ed9990eb6fd48b`.
-/
namespace UPProtocol.CIM1.M1_021.CISRW021
open UPProtocol.Wires.Native
#guard (show Bool from
  let i : Identity := ⟨"T",4,4,.scalar .u32 1 4,"abi",true⟩
  let a : Agreement := ⟨"r",i,i,0,none,1,⟨none,[]⟩,.copy 16 4 true true,none,none⟩
  match prepareRoute a 0 (.forwarding 3 4 true) with
  | .error e => decide (e.cause = .path)
  | .ok _ => false)
end UPProtocol.CIM1.M1_021.CISRW021

/-! ### `UPProtocol.Wires.Serialized.checkReply`
In `UPProtocol/Spec/Wires/Serialized.lean:540` replace `| throw .invalidMetadata` with
`| throw .membership` after `bindSource c.plan p.sender`.
Original guard digest `643e4b70c1d2e39f56673cd665bf97d6dffb9bb655bbee5589d88e187d58ce9b`.
-/
namespace UPProtocol.CIM1.M1_028.CISRW028
open UPProtocol.Wires.Serialized
#guard (show Bool from
  let dep : UPProtocol.Wires.Rpc.Deployment :=
    ⟨none, [(0xf006, ⟨0xf002, 2, 1, none, none⟩)]⟩
  let f : Format := ⟨.raw, 0xf002, 1, false, false⟩
  let d : Composition UPProtocol.Wires.Bytes :=
    ⟨bytesContract f, dep, 0xf006, .response, 100, 100, none, none,
      ⟨dep, [(0xf006, 100)], []⟩⟩
  let c : UPProtocol.Wires.Rpc.Client := {
    tenure := ⟨1,7,0⟩, plan := ⟨⟨.response,1,none,.explicitNone⟩,[],.unconfigured⟩,
    clientID := 1, sent := ⟨0,1⟩, deadline := 20 }
  match checkReply c d ⟨[],⟨"",1,1,1,1⟩,none,0xf006,false⟩ true with
  | .error why => decide (why = .invalidMetadata)
  | .ok _ => false)
end UPProtocol.CIM1.M1_028.CISRW028

/-! ### `UPProtocol.Wires.Replay.bit`
In `UPProtocol/Spec/Wires/Window.lean:93` replace `if h : i < 64 then w.seenBitmap[i] else false`
with `if h : i < 64 then w.seenBitmap[i] else true`.
Original guard digest `c4be4d65e59500df1f916c0d29d5cdadd367e3fa19fdcdb0740df23b574b28bd`.
-/
namespace UPProtocol.CIM1.M1_029.CISRW029
open UPProtocol.Wires.Replay
#guard (show Bool from
  !bit (start 0) 64)
end UPProtocol.CIM1.M1_029.CISRW029
