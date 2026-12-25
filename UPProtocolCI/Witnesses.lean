import UPProtocol.Examples.Execution
import UPProtocol.Examples.Profile
import UPProtocol.Examples.Wires
import UPProtocol.Spec.Transport.Translator
import UPProtocol.Thm.Profile.Execution.Rpc
import UPProtocol.Thm.Safety.Startup
import UPProtocol.Thm.Wires.Rpc

/-!
# UPProtocolCI.Witnesses

The controls below cover the ten repairs with corresponding defect sections.
Each guard also held at `7dc6a17`. The five excluded changes have no controls.
Only a recorded witness rewrite can change a control during a repair.
The schedule control uses `scheduledTimes` across both signatures of
`driveForwardAnswer`. The profile controls exercise `PlainWire` and
`expireIndexOnClockFailure` directly.
-/

/-! #### Subscription expiry -/
namespace UPProtocol.Execution.Examples.Directory.CIWitnessC01
open Subscription
#guard (run {} [.leave 9]).log = [.ok]
end UPProtocol.Execution.Examples.Directory.CIWitnessC01

/-! #### Subscription expiry -/
namespace UPProtocol.Execution.Examples.Directory.CIWitnessC02
open Subscription
private def newLease : Options := { expiry := some 1000, period := some 50 }
#guard sends (run {} [.join 1 newLease, .tick 1001]) = [(.start, 0), (.stop, 1)]
end UPProtocol.Execution.Examples.Directory.CIWitnessC02

/-! #### Single charge -/
namespace UPProtocol.Profile.Examples.CIWitnessC03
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
private def rpcKey : RouteKey := ⟨.response, 0x0001, none, .explicitNone⟩
private def rpcSrc : RawSource := ⟨"srv.example", 2, 1, 1, 0x0001⟩
private def rpcRel : Relation := ⟨"server", rpcSrc, rpcKey, .unconfigured⟩
private def rpcPlan : Plan := ⟨rpcKey, [rpcRel], .unconfigured⟩
private def ch0 : UPProtocol.Wires.Rpc.ChargeHistory := {}
private def ch1 := UPProtocol.Wires.Rpc.postOnce ch0 77 rpcPlan
  (UPProtocol.Wires.Rpc.debit rpcKey .ttl)
#guard ch1.chargedFrames == [77]
end UPProtocol.Profile.Examples.CIWitnessC03

/-! #### Single charge -/
namespace UPProtocol.Profile.Examples.CIWitnessC04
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
private def rpcKey : RouteKey := ⟨.response, 0x0001, none, .explicitNone⟩
private def rpcSrc : RawSource := ⟨"srv.example", 2, 1, 1, 0x0001⟩
private def rpcRel : Relation := ⟨"server", rpcSrc, rpcKey, .unconfigured⟩
private def rpcPlan : Plan := ⟨rpcKey, [rpcRel], .unconfigured⟩
private def ch0 : UPProtocol.Wires.Rpc.ChargeHistory := {}
private def ch1 := UPProtocol.Wires.Rpc.postOnce ch0 77 rpcPlan
  (UPProtocol.Wires.Rpc.debit rpcKey .ttl)
private def ch2 := UPProtocol.Wires.Rpc.postOnce ch1 77 rpcPlan
  (UPProtocol.Wires.Rpc.debit rpcKey .ttl)
#guard ch2.chargedFrames == [77]
end UPProtocol.Profile.Examples.CIWitnessC04

/-! #### Single charge -/
namespace UPProtocol.Profile.Examples.CIWitnessC05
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
private def rpcKey : RouteKey := ⟨.response, 0x0001, none, .explicitNone⟩
private def rpcSrc : RawSource := ⟨"srv.example", 2, 1, 1, 0x0001⟩
private def rpcRel : Relation := ⟨"server", rpcSrc, rpcKey, .unconfigured⟩
private def rpcPlan : Plan := ⟨rpcKey, [rpcRel], .unconfigured⟩
private def ch0 : UPProtocol.Wires.Rpc.ChargeHistory := {}
private def ch1 := UPProtocol.Wires.Rpc.postOnce ch0 77 rpcPlan
  (UPProtocol.Wires.Rpc.debit rpcKey .ttl)
#guard ch1.ledger rpcPlan rpcKey (.element .ttl) == 1
end UPProtocol.Profile.Examples.CIWitnessC05

/-! #### Single charge -/
namespace UPProtocol.Profile.Examples.CIWitnessC06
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
private def rpcKey : RouteKey := ⟨.response, 0x0001, none, .explicitNone⟩
private def rpcSrc : RawSource := ⟨"srv.example", 2, 1, 1, 0x0001⟩
private def rpcRel : Relation := ⟨"server", rpcSrc, rpcKey, .unconfigured⟩
private def rpcPlan : Plan := ⟨rpcKey, [rpcRel], .unconfigured⟩
private def ch0 : UPProtocol.Wires.Rpc.ChargeHistory := {}
private def ch1 := UPProtocol.Wires.Rpc.postOnce ch0 77 rpcPlan
  (UPProtocol.Wires.Rpc.debit rpcKey .ttl)
private def ch2 := UPProtocol.Wires.Rpc.postOnce ch1 77 rpcPlan
  (UPProtocol.Wires.Rpc.debit rpcKey .ttl)
#guard ch2.ledger rpcPlan rpcKey (.element .ttl) == 1
end UPProtocol.Profile.Examples.CIWitnessC06

/-! #### Encoding width -/
namespace UPProtocol.Profile.Execution.Rpc.CIWitnessC07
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
#guard (PlainWire.serialized 65535).encoding == 65535 &&
  pOutcome (sendTo (pBase pInv none { plain := .serialized 65535 })
    { pPlain with outer := some (.serialized 65535 [1] true) }) == pDelivOk
end UPProtocol.Profile.Execution.Rpc.CIWitnessC07

/-! #### Encoding width -/
namespace UPProtocol.Profile.Execution.Rpc.CIWitnessC08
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
private def mismatched : ProfileSystem :=
  sendTo (pBase pInv none { plain := .serialized 7 })
    { pPlain with outer := some (.serialized 8 [1] true) }
#guard (PlainWire.serialized 7).encoding == 7 && pOutcome mismatched == none &&
  mismatched.ingress.encoding == 1 && mismatched.ingress.totalClientRefusals == 1
end UPProtocol.Profile.Execution.Rpc.CIWitnessC08

/-! #### Expiry index -/
namespace UPProtocol.Profile.Execution.Rpc.CIWitnessC09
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
private def failedRead : ProfileSystem := stepProfile (pBase pProtInv) (.wallFailed 105) .closeDue
#guard pOutcome failedRead == pExpired && failedRead.ingress.deadlineClockFailures == 1 &&
  failedRead.routeFaults pMeth .deadlineClockFailure == 1 &&
  failedRead.ingress.totalClientRefusals == 0
end UPProtocol.Profile.Execution.Rpc.CIWitnessC09

/-! #### Expiry index -/
namespace UPProtocol.Profile.Execution.Rpc.CIWitnessC10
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
private def again : ProfileSystem :=
  stepProfile (stepProfile (pBase pInv none { plain := .serialized 0 }) (.wallFailed 105) .closeDue)
    (.wallFailed 106) .closeDue
#guard pOutcome again == pExpired && again.ingress.deadlineClockFailures == 1 &&
  faultObservation again pMeth .deadlineClockFailure == 1
end UPProtocol.Profile.Execution.Rpc.CIWitnessC10

/-! #### Claim expiry -/
namespace UPProtocol.Profile.Examples.WireChecks.CIWitnessC11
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
open UPProtocol.Wires
open UPProtocol.Wires.E2E
open UPProtocol.Wires.Native
open UPProtocol.Profile.Wires.Sender
open UPProtocol.Profile.Wires.Rpc
open UPProtocol.Profile.Wires.Native
private def server : RawSource := ⟨"s",1,1,1,1⟩
private def key : RouteKey := ⟨.response,1,none,.explicitNone⟩
private def plan : Plan := ⟨key, [⟨"s",server,key,.unconfigured⟩],.unconfigured⟩
private def client : UPProtocol.Wires.Rpc.Client :=
  {tenure := ⟨1,1,1⟩, plan := plan, clientID := 1, sent := ⟨1,1⟩, deadline := 100}
#guard (UPProtocol.Wires.Rpc.expire client 100).timeout.isNone
end UPProtocol.Profile.Examples.WireChecks.CIWitnessC11

/-! #### Claim expiry -/
namespace UPProtocol.Profile.Examples.WireChecks.CIWitnessC12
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
open UPProtocol.Wires
open UPProtocol.Wires.E2E
open UPProtocol.Wires.Native
open UPProtocol.Profile.Wires.Sender
open UPProtocol.Profile.Wires.Rpc
open UPProtocol.Profile.Wires.Native
private def server : RawSource := ⟨"s",1,1,1,1⟩
private def key : RouteKey := ⟨.response,1,none,.explicitNone⟩
private def plan : Plan := ⟨key, [⟨"s",server,key,.unconfigured⟩],.unconfigured⟩
private def client : UPProtocol.Wires.Rpc.Client :=
  {tenure := ⟨1,1,1⟩, plan := plan, clientID := 1, sent := ⟨1,1⟩, deadline := 100}
#guard (UPProtocol.Wires.Rpc.expire client 101).timeout == some .deadline
end UPProtocol.Profile.Examples.WireChecks.CIWitnessC12

/-! #### Shutdown wait -/
namespace UPProtocol.Wires.Examples.CIWitnessC13
open E2E
open Native
#guard advance .idle .wake == .pending
end UPProtocol.Wires.Examples.CIWitnessC13

/-! #### Shutdown wait -/
namespace UPProtocol.Wires.Examples.CIWitnessC14
open E2E
open Native
#guard advance (.bounded ⟨10,some 11⟩ none) .cancel == .expired
end UPProtocol.Wires.Examples.CIWitnessC14

/-! #### Shutdown wait -/
namespace UPProtocol.Wires.Examples.CIWitnessC15
open E2E
open Native
#guard advance (.bounded ⟨10,some 10⟩ none) .cancel == .cancelled
end UPProtocol.Wires.Examples.CIWitnessC15

/-! #### Shutdown wait -/
namespace UPProtocol.Wires.Examples.CIWitnessC16
open E2E
open Native
open UPProtocol.Wires.Native
#guard advance (.bounded ⟨10, some 7⟩ none) .sendFailure == .failed
end UPProtocol.Wires.Examples.CIWitnessC16

/-! #### Shutdown wait -/
namespace UPProtocol.Wires.Examples.CIWitnessC17
open E2E
open Native
open UPProtocol.Wires.Native
#guard advance (.bounded ⟨10, some 7⟩ none) .peerLoss == .reportedLoss
end UPProtocol.Wires.Examples.CIWitnessC17

/-! #### Service schedule -/
namespace UPProtocol.Transport.SomeIp.CIWitnessC18
-- The control keeps the documented re-offer schedule: whole intervals after the first offer while
-- t <= deadline, then the FW10 stop at deadline + 1; a zero interval still advances by 1 ms.
#guard scheduledTimes { interval := 10 } 1470 1500 == [1480, 1490, 1500, 1501] &&
  scheduledTimes { interval := 0 } 1497 1500 == [1498, 1499, 1500, 1501] &&
  scheduledTimes { interval := 5 } 1500 1500 == [1501]
end UPProtocol.Transport.SomeIp.CIWitnessC18

/-! #### Response identity -/
namespace UPProtocol.Profile.Execution.Rpc.CIWitnessC19
open UPProtocol.Execution
open UPProtocol.Execution.Rpc
open UPProtocol.Wires.E2E
private def pSrc : Uri := ⟨"a", 5, 1, 1, 0⟩
private def pMeth : Uri := ⟨"b", 7, 1, 1, 1⟩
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
private def pOk : ArrivalEvidence := pEv pAns (pReply 0 0 0 [1])
private def pOutcome (m : ProfileSystem) : Option ProfileEnd :=
  (m.slots false).bind ProfileSlot.outcome
private def pDelivOk : Option ProfileEnd := some (.delivered ⟨0, some [1], none, none, none⟩)
private def sendTo (m : ProfileSystem) (e : ArrivalEvidence) (w : Nat := 102) : ProfileSystem :=
  stepProfile m (.both w) (.deliver false 0 e)
#guard pOutcome (sendTo (pBase pProtInv) pOk) == pDelivOk
end UPProtocol.Profile.Execution.Rpc.CIWitnessC19

/-! #### Claim diagnostics, setup diagnostics -/
namespace UPProtocol.Safety.Regression.CIWitnessC20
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
#guard enters setup
end UPProtocol.Safety.Regression.CIWitnessC20

/-! #### Setup diagnostics -/
namespace UPProtocol.Safety.Regression.CIWitnessC21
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
#guard modes.all fun m => enters { setup with mode := m }
end UPProtocol.Safety.Regression.CIWitnessC21

/-! #### Claim diagnostics -/
namespace UPProtocol.Safety.Regression.CIWitnessC22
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
  let s := { setup with utcNs := none }
  let out := prepare { s with capacity := requiredCapacity s }
  out.errors == [(.transport, .clocks 4 .nonSetter)] && out.stored == some (reportFor s)
end UPProtocol.Safety.Regression.CIWitnessC22

/-! #### Claim expiry -/
namespace UPProtocol.Wires.Rpc.CIWitnessC23
open E2E
open Replay
private def sampleRpcKey : RouteKey := ⟨.response, 1, none, .explicitNone⟩
private def sampleRpcPlan : Plan := ⟨sampleRpcKey, [], .unconfigured⟩
private def sampleClient : Client :=
  { tenure := ⟨1, 7, 0⟩, plan := sampleRpcPlan, clientID := 1, sent := ⟨0, 1⟩, deadline := 20 }
#guard (step (α := Unit) sampleClient (some 20) .timer).call.openCall == true
end UPProtocol.Wires.Rpc.CIWitnessC23

/-! #### Claim expiry -/
namespace UPProtocol.Wires.Rpc.CIWitnessC24
open E2E
open Replay
private def sampleRpcKey : RouteKey := ⟨.response, 1, none, .explicitNone⟩
private def sampleRpcPlan : Plan := ⟨sampleRpcKey, [], .unconfigured⟩
private def sampleClient : Client :=
  { tenure := ⟨1, 7, 0⟩, plan := sampleRpcPlan, clientID := 1, sent := ⟨0, 1⟩, deadline := 20 }
#guard (step (α := Unit) sampleClient (some 21) .timer).timeout == some .deadline
end UPProtocol.Wires.Rpc.CIWitnessC24

/-! #### Claim expiry -/
namespace UPProtocol.Wires.Rpc.CIWitnessC25
open E2E
open Replay
private def sampleRpcKey : RouteKey := ⟨.response, 1, none, .explicitNone⟩
private def sampleRpcPlan : Plan := ⟨sampleRpcKey, [], .unconfigured⟩
private def sampleClient : Client :=
  { tenure := ⟨1, 7, 0⟩, plan := sampleRpcPlan, clientID := 1, sent := ⟨0, 1⟩, deadline := 20 }
#guard (step (α := Unit) sampleClient none .timer).timeout == some .deadline
end UPProtocol.Wires.Rpc.CIWitnessC25

/-! #### Claim expiry -/
namespace UPProtocol.Wires.Rpc.CIWitnessC26
open E2E
open Replay
private def sampleRpcKey : RouteKey := ⟨.response, 1, none, .explicitNone⟩
private def sampleRpcPlan : Plan := ⟨sampleRpcKey, [], .unconfigured⟩
private def sampleClient : Client :=
  { tenure := ⟨1, 7, 0⟩, plan := sampleRpcPlan, clientID := 1, sent := ⟨0, 1⟩, deadline := 20 }
#guard (step (α := Unit) {sampleClient with openCall := false} none .timer).timeout == none
end UPProtocol.Wires.Rpc.CIWitnessC26
