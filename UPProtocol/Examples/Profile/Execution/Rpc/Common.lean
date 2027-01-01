-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Thm.Profile.Execution.Rpc

/-!
# Shared fixtures for `UPProtocol.Examples.Profile.Execution.Rpc`

Reusable client, server, and native-wire fixtures shared across the concrete RPC trace
submodules under `UPProtocol/Examples/Profile/Execution/Rpc/`.
-/

namespace UPProtocol.Examples.Profile.Execution.Rpc.Common

open UPProtocol.Execution
open UPProtocol.Execution.Rpc
open UPProtocol.Profile.Execution.Rpc
open UPProtocol.Wires.E2E

/-- Default client source URI fixture. -/
def pSrc : Uri := ⟨"a", 5, 1, 1, 0⟩

/-- Default RPC method URI fixture. -/
def pMeth : Uri := ⟨"b", 7, 1, 1, 1⟩

/-- Empty-host alias of `pMeth`. -/
def pBare : Uri := { pMeth with host := "" }

/-- Unprotected client invocation fixture. -/
def pInv : Invocation := { method := pMeth, source := pSrc, micros := 10000 }

/-- Protected client invocation fixture with local authority `"b"`. -/
def pProtInv : Invocation := { pInv with protectedRoute := true, localAuthority := "b" }

/-- Default successful RPC response fixture. -/
def pAns : Response :=
  ⟨1, 0, pMeth, pSrc, 10, .cs4, some 0, some [1], none⟩

/-- Default single-sender protected response plan fixture. -/
def pPlan : Plan :=
  let key : RouteKey := ⟨.response,1,none,.named "b"⟩
  ⟨key,[⟨"server",rawFields pMeth,key,.name "b"⟩],.name "b"⟩

/-- Default client request echo tag fixture. -/
def pTag : RequestTag := ⟨4,⟨2,3⟩⟩

/-- Raw serialized RPC composition fixture with configurable capacity, route bound,
allocation mode, and error-detail format. -/
def rpcBytes (kind : Kind) (cap bound : Nat) (alloc detail : Bool := false) :
    UPProtocol.Wires.Serialized.Composition UPProtocol.Wires.Bytes :=
  let raw : UPProtocol.Wires.Serialized.Format := ⟨.raw,0xf002,1,false,alloc⟩
  let err := if detail then some raw else none
  let dep : UPProtocol.Wires.Rpc.Deployment :=
    ⟨none,[(0xf001,⟨0xf002,2,1,err.map (·.grammarId),none⟩)]⟩
  ⟨UPProtocol.Wires.Serialized.bytesContract raw,dep,0xf001,kind,cap,bound,
    err,none,⟨dep,[(0xf001,cap)],[]⟩⟩

/-- Default serialized response composition fixture. -/
def pWire : Composition := .serialized (rpcBytes .response 64 64)

/-- Default client protection configuration fixture. -/
def pCfg : Protection := ⟨pMeth,"client",pPlan,⟨952193790,[952193790]⟩,pTag,pWire⟩

/-- Default protected client binding fixture. -/
def pBinding : Binding := { protection := some pCfg }

/-- Build a submitted single-call profile system starting at time 100. -/
def pBase (i : Invocation) (peer : Option PeerTie := none)
    (binding : Binding := pBinding) : ProfileSystem :=
  runProfile [(.both 100, .invoke 0 i peer binding), (.both 100, .act 0 0 (.submit .ok))]

/-- Attach the 8-byte big-endian E2E CRC between header and body bytes. -/
def withCRC (head body : UPProtocol.Wires.Bytes) : UPProtocol.Wires.Bytes :=
  head ++ UPProtocol.Wires.writeBE 8 (crc (head ++ body)).toNat ++ body

/-- Encode a protected RPC reply packet with CRC for the given row, status, refusal kind,
and body bytes. -/
def pReply (row status kind : Nat) (body : UPProtocol.Wires.Bytes)
    (tag : RequestTag := pTag) (server : Nat := 952193790) : UPProtocol.Wires.Bytes :=
  let be := UPProtocol.Wires.writeBE
  withCRC (be 4 server ++ be 4 (48 + body.length) ++ be 6 tag.sent.counter ++
    be 10 tag.sent.incarnation ++ be 4 tag.client ++ [3] ++ be 1 row ++ be 2 status ++
    be 1 kind ++ List.replicate 7 0) body

/-- Construct serialized arrival evidence for a response and outer packet bytes. -/
def pEv (response : Response) (packet : UPProtocol.Wires.Bytes) : ArrivalEvidence :=
  { response, responseCreatedAt := 101, outer := some (.serialized 0xf001 packet true) }

/-- Construct arrival evidence with an absent outer payload and the given response status code. -/
def pAbsent (code : RawCode) : ArrivalEvidence :=
  { response := { pAns with code := some code, body := none }, responseCreatedAt := 101,
    outer := none }

/-- Aborted header-only response fixture. -/
def pAborted : Response := { pAns with code := some 10, body := none }

/-- Advisory wire refusal arrival evidence for refusal kind `k`. -/
def pAdv (k : Nat) : ArrivalEvidence := pEv pAborted (pReply 3 10 k [])

/-- Final wire refusal arrival evidence for refusal kind `k`. -/
def pFinal (k : Nat) : ArrivalEvidence := pEv pAborted (pReply 2 10 k [])

/-- Valid protected OK arrival evidence carrying `[1]`. -/
def pOk : ArrivalEvidence := pEv pAns (pReply 0 0 0 [1])

/-- Valid plain serialized arrival evidence carrying `[1]`. -/
def pPlain : ArrivalEvidence :=
  { response := pAns, responseCreatedAt := 101, outer := some (.serialized 0 [1] true) }

/-- Cleanup pass marking all three client owners ready. -/
def pAll : Pass :=
  { ready := [.request, .result, .callback], waiting := [], nonwaiting := true }

/-- Read the committed outcome of slot 0, if any. -/
def pOutcome (m : ProfileSystem) : Option ProfileEnd :=
  (m.slots 0).bind ProfileSlot.outcome

/-- Expected delivered outcome for `pOk` / `pPlain`. -/
def pDelivOk : Option ProfileEnd := some (.delivered ⟨0, some [1], none, none, none⟩)

/-- Expected delivered outcome on deadline expiry. -/
def pExpired : Option ProfileEnd :=
  some (.delivered (ProfileDelivery.ofUCode .deadlineExceeded))

/-- Deliver arrival evidence `e` to slot 0 at wall/mono time `w`. -/
def sendTo (m : ProfileSystem) (e : ArrivalEvidence) (w : Nat := 102) : ProfileSystem :=
  stepProfile m (.both w) (.deliver 0 0 e)

set_option maxRecDepth 6000 in
/-- Default peer tie fixture for `pMeth` incarnation 7. -/
def peer : PeerTie := ⟨pMeth,7⟩

section ServerFixtures
open UPProtocol.Wires

set_option maxRecDepth 9000 in
/-- Default native value layout identity fixture (16 bytes, alignment 8). -/
def layout : Native.Identity := ⟨"value",16,8,.scalar .u64 2 16,"abi",true⟩

set_option maxRecDepth 9000 in
/-- Default native wire agreement fixture. -/
def agreement : Native.Agreement :=
  { route := "method", expected := layout, built := layout, encoding := 0xf002
    release := some ⟨layout,0xf002,[⟨0,16⟩],"e2e-native-v1"⟩
    peerGeneration := 7, deployment := ⟨some 0xf002,[]⟩
    path := .direct ⟨some 2,2,false,2⟩, copyService := none }

set_option maxRecDepth 9000 in
private theorem agreement_ok : Native.setup agreement 48 = none := by
  simp (disch := decide) [Native.setup, Native.setupFor, agreement, layout, Native.extent,
    Native.offset, Native.flatten, guard, Native.completeFor, Native.NativeProfile.v1,
    Native.width, Native.readable,
    List.mergeSort_of_pairwise, ite_eq_left, Native.supportedHeader, Native.eligiblePath,
    Native.Trust.eligible] <;> decide

/-- Boxed proof witness that `agreement` passes neutral native setup for a 48-byte E2E header. -/
def agreementOkWitness : PLift (Native.setup agreement 48 = none) := ⟨agreement_ok⟩

set_option maxRecDepth 9000 in
/-- Default native profile context fixture. -/
def context19 : UPProtocol.Profile.Wires.Native.ProfileContext :=
  { record := ⟨UPProtocol.Profile.Wires.Native.profileName,0xf002,some 0xf002⟩
    domain := .rustOnly, ports := ⟨2,some 2,2,some .oneWay,false⟩, addressLimit := 4096
    peerWriter := some ⟨layout,7,none⟩ }

set_option maxRecDepth 9000 in
/-- Complete native value verification evidence fixture. -/
def completeChecks : UPProtocol.Profile.Wires.Native.ValueEvidence :=
  ⟨true,true,true,true,true,true⟩

set_option maxRecDepth 9000 in
/-- Construct a native payload fixture from source URI, packet bytes, writer presence,
and value-check evidence. -/
def image (src : Uri) (bs : UPProtocol.Wires.Bytes) (writer : Bool)
    (checks : UPProtocol.Profile.Wires.Native.ValueEvidence := completeChecks) : Payload :=
  .native
    { packet := ⟨bs,rawFields src,some 0,0xf002,true⟩, base := 8, capacity := 64
      writer := if writer then some { identity := layout, generation := 7 } else none
      generation := 7, initialized := bs.length, exclusive := true, records := .owned } checks

set_option maxRecDepth 9000 in
/-- Submitted protected client call configured for native responses. -/
def nativeCall : ProfileSystem :=
  let cfg := { pCfg with wire := .native agreement context19 agreement_ok }
  pBase pProtInv none { protection := some cfg }

set_option maxRecDepth 9000 in
/-- Default 16-byte native value body fixture. -/
def valueBody : UPProtocol.Wires.Bytes := List.replicate 16 1

set_option maxRecDepth 9000 in
/-- Wrap a native payload into client arrival evidence matching `valueBody`. -/
def nativeEv (p : Payload) : ArrivalEvidence :=
  { pOk with
    response := { pAns with body := some (innerBytes valueBody) }
    outer := some p }

set_option maxRecDepth 9000 in
/-- Default protected server request route key fixture. -/
def rKey : RouteKey := ⟨.request,1,some (rawFields pMeth),.explicitNone⟩

set_option maxRecDepth 9000 in
/-- Derived E2E data ID for `pSrc` on `rKey`. -/
def rId : Nat := 2432509981

set_option maxRecDepth 9000 in
/-- Derived E2E data ID for the alternate declared sender on `rKey`. -/
def altId : Nat := 3237291388

set_option maxRecDepth 9000 in
/-- Expected request tag for `rId` with stamp `⟨2, 3⟩`. -/
def rTag : RequestTag := ⟨rId,⟨2,3⟩⟩

set_option maxRecDepth 9000 in
/-- Default serialized protected request codec fixture. -/
def serialCodec : RequestCodec :=
  let dep : UPProtocol.Wires.Rpc.Deployment := ⟨none,[(0xf001,⟨0xf002,2,1,none,none⟩)]⟩
  .serialized ⟨Serialized.bytesContract ⟨.raw,0xf002,1,false,true⟩,dep,0xf001,.request,64,64,
      none,none,⟨dep,[(0xf001,64)],[]⟩⟩

set_option maxRecDepth 9000 in
/-- Default native protected request codec fixture. -/
def nativeCodec : RequestCodec := .native agreement context19 agreement_ok

set_option maxRecDepth 9000 in
/-- Initialize a two-sender checked server receiver for `wire` and replay strictness. -/
def startReceiver (wire : RequestCodec) (strict : Bool) : Option Receiver := do
  let dest := rawFields pMeth
  let other := rawFields { pSrc with host := "alternate" }
  let plan : Plan := ⟨rKey,[⟨"client",rawFields pSrc,rKey,.unconfigured⟩,
    ⟨"other",other,rKey,.unconfigured⟩],.unconfigured⟩
  let role : UPProtocol.Profile.Wires.Sender.SendingRole :=
    ⟨"server",⟨.response,1,none,.explicitNone⟩,dest,.unconfigured⟩
  let t ← (UPProtocol.Profile.Wires.Rpc.rustTable plan
    (fun _ => if strict then .counter else .nonIncreasing)
    ⟨.asil,.e2e,if strict then .locked else .off⟩ (fun _ => ⟨2,by decide,by decide⟩)).toOption
  let r ← (UPProtocol.Profile.Wires.Sender.openBoundResponder role none).toOption
  return ⟨r,t,wire⟩

set_option maxRecDepth 9000 in
/-- Advance a receiver's replay table with a newer stamp and optionally acquire a hold. -/
def preparedReceiver (rx : Receiver) (older held : Bool) : Receiver :=
  let t := rx.current
  let s : Stamp := ⟨3,4⟩
  let start := if older then UPProtocol.Profile.Wires.Rpc.RustTable.resume
    (Replay.transact t.table rId s).table (.step rId s t.checked) else t
  let lock := UPProtocol.Profile.Wires.Rpc.RustTable.resume
    (Replay.acquire start.table rId s).table (.lock rId s start.checked)
  { rx with current := if held then lock else start }

set_option maxRecDepth 9000 in
/-- Build a registered protected server profile system. -/
def server (kind : ResultType := .record) (wire : RequestCodec := serialCodec)
    (strict : Bool := true) (older held : Bool := false) : ProfileSystem :=
  let rx := (startReceiver wire strict).map (preparedReceiver · older held)
  stepProfile { receiver := rx } (.both 100) (.register pMeth kind)

set_option maxRecDepth 9000 in
/-- Build a registered plain server profile system. -/
def plainServer (wire : PlainWire := .serialized 0) : ProfileSystem :=
  stepProfile { plain := wire } (.both 100) (.register pMeth .record)

set_option maxRecDepth 9000 in
/-- Default request replay policy fixture. -/
def policy : Replay.Policy := ⟨.request,false,false,⟨2,by decide,by decide⟩⟩

set_option maxRecDepth 9000 in
/-- Default serialized server wire snapshot fixture. -/
def xWire : ServerWire :=
  ⟨.serialized (rpcBytes .request 64 64 true),⟨rId,[rId,altId]⟩,policy,.init,none,none,none⟩

set_option maxRecDepth 9000 in
/-- Default native server wire snapshot fixture. -/
def xNative : ServerWire := { xWire with wire := .native agreement context19 agreement_ok }

set_option maxRecDepth 9000 in
/-- Encode a protected request packet with CRC for sender `id` and `body`. -/
def requestBytes (id : Nat) (body : UPProtocol.Wires.Bytes) : UPProtocol.Wires.Bytes :=
  withCRC (originHeader ⟨BitVec.ofNat 32 id,2,0,3⟩ (BitVec.ofNat 32 (48 + body.length)) true) body

set_option maxRecDepth 9000 in
/-- Build a serialized protected request payload for sender `id`. -/
def requestPayload (id : Nat := rId) (decoded : Bool := true) : Payload :=
  .serialized 0xf001 (requestBytes id [42]) decoded

set_option maxRecDepth 9000 in
/-- Default protected server request fixture. -/
def srv : ServerRequest :=
  { id := 0, method := pMeth, source := pSrc, createdAt := 100, ttl := 10
    protection := some xWire, payload := some (requestPayload rId) }

set_option maxRecDepth 9000 in
/-- Default plain server request fixture. -/
def plainSrv : ServerRequest :=
  { srv with protection := none, payload := some (.serialized 0 [42] true) }

set_option maxRecDepth 9000 in
/-- Admit a server request at wall/mono time `w`. -/
def acceptAt (m : ProfileSystem) (req : ServerRequest) (w : Nat := 105)
    (send : Bool := true) : ProfileSystem :=
  stepProfile m (.both w) (.serverAdmit req send)

set_option maxRecDepth 9000 in
/-- Single empty-authority sender response plan configured with locality `loc`. -/
def localPlan (loc : Locality) : Plan :=
  let k := {pPlan.key with locality := loc}
  let c := Configured.ofLocality loc
  ⟨k,[⟨"server",rawFields pBare,k,c⟩],c⟩

end ServerFixtures

end UPProtocol.Examples.Profile.Execution.Rpc.Common
