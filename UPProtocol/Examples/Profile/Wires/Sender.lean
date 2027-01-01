-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Thm.Profile.Wires.Sender

/-!
# Executable ground tests and concrete regressions for `UPProtocol.Thm.Profile.Wires.Sender`

Relocated from `UPProtocol.Thm.Profile.Wires.Sender` so `UPProtocol/Thm/` holds strictly symbolic parameterized theorems.
-/

namespace UPProtocol

namespace Profile

namespace Wires

namespace Sender
open UPProtocol.Wires
open UPProtocol.Wires.E2E

private def configuredRole (response : Bool) (loc cfg : Locality) : SendingRole :=
  let n := if response then 1 else 0x8001
  ⟨"sender", ⟨if response then .response else .publish, n, none, loc⟩,
    ⟨"", 1, 1, 1, n⟩, Configured.ofLocality cfg⟩

private def bothRoles (loc cfg : Locality) (pass : Bool) : Bool :=
  (openBoundSender (configuredRole false loc cfg) none (some 1) (some 2)).isOk == pass &&
  (openBoundResponder (configuredRole true loc cfg) none).isOk == pass

#guard bothRoles .explicitNone .missing true

#guard bothRoles .missing .missing false

#guard bothRoles .explicitNone (.named "") false

#guard bothRoles .explicitNone (.named "srv") false

#guard bothRoles (.named "srv") (.named "srv") true

#guard match openBoundSender (configuredRole false .explicitNone .missing) none
    (some (2^48)) (some 0) with
  | .error (.widthError .start) => true
  | _ => false

-- Accept an actual protected request, then send a reply with a distinct server ID.
private def server : RawSource := ⟨"service",1,1,1,1⟩

private def client : RawSource := ⟨"client",2,1,1,0⟩

private def request : RouteKey := ⟨.request,1,some server,.explicitNone⟩

private def service : SendingRole :=
  ⟨"service",⟨.response,1,none,.explicitNone⟩,server,.unconfigured⟩

private def checkedTable (k : RouteKey) (src : RawSource) : Option Rpc.RustTable :=
  let p : Plan := ⟨k,[⟨"client",src,k,.unconfigured⟩],.unconfigured⟩
  (Rpc.rustTable p (fun _ => .counter) ⟨.asil,.e2e,.locked⟩
    (fun _ => ⟨2,by decide,by decide⟩)).toOption

private def origin : E2E.Sender := ⟨.ofNat 32 ((deriveID request client).getD 0),10,11,1,true⟩

private def incoming : Replay.Arrival :=
  ⟨client,(finish origin true (some [5])).2.toOption.getD [],true,true⟩

private def serial : Serialized.Composition Bytes :=
  let dep : Rpc.Deployment := ⟨none,[(0xf006,⟨0xf002,2,1,none,none⟩)]⟩
  ⟨Serialized.bytesContract ⟨.raw,0xf002,1,false,false⟩,dep,0xf006,.response,64,64,
    none,none,⟨dep,[(0xf006,64)],[]⟩⟩

private def serialInput (a : Replay.Arrival) : RequestInput :=
  .serialized {serial with kind := .request} a serial.outer true true

private def checked (r : BoundResponder) : Option (RequestTag r) :=
  (checkedTable request client).bind fun t => checkRequest r t (serialInput incoming)

private def nativeAt (n : Nat) : Native.Agreement :=
  let i : Native.Identity := ⟨"value",n,1,if n = 0 then .empty else .scalar .u8 1 1,"abi",true⟩
  let spans := if n = 0 then [] else [Native.Span.mk 0 1]
  ⟨"rpc",i,i,0xf020,some ⟨i,0xf020,spans,"e2e-native-v1"⟩,0,⟨some 0xf020,[]⟩,
    .direct ⟨some 1,1,false,1⟩,none,none⟩

private def echoesInput (r : BoundResponder) (bs : Bytes) : Bool :=
  field bs 0 4 == r.derivedID && field bs 0 4 != field bs 24 4 &&
    field bs 24 4 == origin.dataID.toNat && stamp bs == stamp incoming.payload &&
    integrity .response bs (bs.drop 48) true

private def sendRow (r : BoundResponder) (tag : RequestTag r) (n : Nat)
    (row : ReplyRow) : Bool :=
  let a := nativeAt n
  let body := if row.result = 0 then some (List.replicate n 7) else none
  (replyNativeBound a r tag row body).toOption.any fun bs =>
    echoesInput r bs && bs.length == (if body.isSome then 48 + n else 48) &&
      (Native.writeOnce (.granted .owned (Native.extent a 48)) a 48 bs).bind Native.transmit ==
        some (.sent 1)

#guard (checkedTable request client).any fun t => match (Replay.receive t.table incoming).stage with
  | .committed j => j.refusal.isNone
  | _ => false

#guard (openBoundResponder service none).toOption.any fun r =>
  (checked r).any fun tag =>
    (replySerializedBound serial r tag ⟨0,.ok,0⟩ (.value [7]) true).toOption.any
      (echoesInput r) &&
    [0,1].all fun n =>
      [ReplyRow.mk 0 .ok 0, ⟨1,.unknown,0⟩, ⟨2,.aborted,2⟩, ⟨3,.aborted,2⟩].all
        (sendRow r tag n)

namespace Admission

private def endpoint (host : String) : RawSource := ⟨host,1,1,1,1⟩

private def role (host : String) : SendingRole :=
  ⟨host,⟨.response,1,none,.explicitNone⟩,endpoint host,.unconfigured⟩

private def src : RawSource := ⟨"c",2,1,1,0⟩

private def key (host : String) : RouteKey := ⟨.request,1,some (endpoint host),.explicitNone⟩

private def table (host : String) := checkedTable (key host) src

private def sender (host : String) : E2E.Sender :=
  ⟨.ofNat 32 ((deriveID (key host) src).getD 0),if host == "a" then 10 else 20,
    11,if host == "a" then 1 else 2,true⟩

private def arrival (host : String) : Replay.Arrival :=
  ⟨src,(finish (sender host) true (some [5])).2.toOption.getD [],true,true⟩

private def wire := nativeAt 1

private def genuine (r : BoundResponder) (requestBytes bs : Bytes) : Bool :=
  integrity .response bs (bs.drop 48) true && field bs 0 4 == r.derivedID &&
    field bs 24 4 == field requestBytes 0 4 && stamp bs == stamp requestBytes

private def asSerial (r : BoundResponder) (tag : RequestTag r) :=
  (replySerializedBound serial r tag ⟨0,.ok,0⟩ (.value [7]) true).toOption

private def asNative (r : BoundResponder) (tag : RequestTag r) :=
  (replyNativeBound wire r tag ⟨0,.ok,0⟩ (some [7])).toOption

private def both (r : BoundResponder) (t : Rpc.RustTable) (input : RequestInput)
    (bs : Bytes) : Bool :=
  (checkRequest r t input).any fun tag =>
    (asSerial r tag).any (genuine r bs) && (asNative r tag).any (genuine r bs)

private def neither (r : BoundResponder) (t : Rpc.RustTable) (input : RequestInput) : Bool :=
  let tag := checkRequest r t input
  tag.isNone && (tag.bind (asSerial r)).isNone && (tag.bind (asNative r)).isNone

private def crossed : Bool :=
  (table "a").any fun ta => (table "b").any fun tb =>
  (openBoundResponder (role "a") none).toOption.any fun ra =>
  (openBoundResponder (role "b") none).toOption.any fun rb =>
  let a := arrival "a"
  let b := arrival "b"
  ra.role.key.resource == rb.role.key.resource && ra.derivedID != rb.derivedID &&
    ta.table.plan.key.sink != tb.table.plan.key.sink &&
    field b.payload 0 4 != field a.payload 0 4 &&
    (stamp b.payload).counter != (stamp a.payload).counter &&
    (stamp b.payload).incarnation != (stamp a.payload).incarnation &&
    (Replay.preflight ta.table b).toOption.isNone &&
    both ra ta (serialInput a) a.payload && both rb tb (serialInput b) b.payload &&
    neither ra tb (serialInput b) && neither rb ta (serialInput a)

private def ctx : Native.ProfileContext :=
  {record := ⟨Native.profileName,0xf020,none⟩, domain := .rustOnly,
   ports := ⟨1,some 1,1,some .oneWay,false⟩, addressLimit := 1024,
   peerWriter := some ⟨wire.expected,0,none⟩}

private def frame (host : String) : Native.Frame :=
  let bs := (Native.emitValue wire (sender host) true [5]).2.toOption.getD []
  ⟨⟨bs,src,none,wire.encoding,true⟩,64,64,ctx.peerWriter,1,bs.length,true,.owned⟩

private def nativeInput (f : Native.Frame) : RequestInput :=
  .native ctx wire f (fun _ => true) .stable []

private def refused : Bool :=
  (table "a").any fun t =>
  (openBoundResponder (role "a") none).toOption.any fun r =>
  let f := frame "a"
  let bad := {f with packet.encoding := wire.encoding + 1}
  let reject := Native.transition ctx (.ingress t) wire bad none (fun _ => true)
  reject.report.charge.map (·.cause) == some .unprotected &&
    reject.report.probes.wireInvocations == 0 && reject.report.update.isNone &&
    (Native.ingress t.table wire bad.packet).update.isSome &&
    neither r t (nativeInput bad) && both r t (nativeInput f) f.packet.bytes

#guard crossed

#guard refused

/-- Two checked Locked ASIL services share method 1. Only their own requests yield replies. -/
theorem crossed_services_refused : crossed = true := by decide +kernel

/-- Only the encoding changes from 0xf020 to 0xf021. Both bound paths lose the tag. -/
theorem prewire_refused : refused = true := by decide +kernel

-- Equal identities after completion agree. A different component of the URI never does.
#guard (openBoundResponder (role "a") none).toOption.any fun r =>
  let localKey := {key "" with locality := .named "a"}
  corresponding r localKey && !corresponding r {localKey with locality := .named "b"} &&
    [{endpoint "a" with typeId := 2}, {endpoint "a" with instanceId := 2},
      {endpoint "a" with major := 2}].all fun other =>
        !corresponding r {key "a" with sink := some other}

#guard (table "a").any fun t => (openBoundResponder (role "a") none).toOption.any fun r =>
  let a := arrival "a"
  let d := {serial with kind := .request}
  let f := frame "a"
  let cp := {wire with path := .copy 256 64 true true}
  neither r t (.serialized d a (d.outer + 1) true true) &&
    neither r t (.serialized d a d.outer false true) &&
    neither r t (serialInput {a with onTime := false}) &&
    neither r t (serialInput {a with payload := a.payload.dropLast}) &&
    neither r t (nativeInput {f with packet.present := false}) &&
    neither r t (.native ctx wire f (fun _ => false) .stable []) &&
    neither r t (nativeInput {f with writer := none}) &&
    neither r t (.native ctx cp f (fun _ => true) .unstable []) &&
    both r t (.native ctx cp f (fun _ => true) .stable []) f.packet.bytes &&
    neither r t (.native ctx cp f (fun _ => true) .stable [(⟨1, 1, 256⟩, (256, 64))]) &&
    neither r t (.native ctx cp f (fun _ => true) .stable [(⟨1, 1, 300⟩, (300, 8))]) &&
    both r t (.native ctx cp f (fun _ => true) .stable [(⟨1, 1, 512⟩, (512, 64))])
      f.packet.bytes

#guard (table "b").any fun tb => (openBoundResponder (role "a") none).toOption.any fun ra =>
  neither ra tb (nativeInput (frame "b"))

-- A duplicate receives its advisory under either encoding. A non-corrupt undeclared ID
-- receives only InvalidArgument. A caller asking for success cannot change those rows.
private def refusal (r : BoundResponder) (t : Rpc.RustTable) (input : RequestInput)
    (bs : Bytes) (result status kind : Nat) : Bool :=
  (checkRequest r t input).any fun tag =>
    let ok := fun bytes => genuine r bs bytes && field bytes 29 1 == result &&
      field bytes 30 2 == status && field bytes 32 1 == kind
    (asSerial r tag).isNone && (asNative r tag).isNone &&
      (replySerializedBound serial r tag ⟨0,.ok,0⟩ (.detail none) true).toOption.any ok &&
      (replyNativeBound wire r tag ⟨0,.ok,0⟩ none).toOption.any ok

#guard (table "a").any fun t => (openBoundResponder (role "a") none).toOption.any fun r =>
  let a := arrival "a"
  let f := frame "a"
  let id := field a.payload 0 4
  let sent := stamp a.payload
  let joined := Rpc.RustTable.resume (Replay.transact t.table id sent).table
    (.step id sent t.checked)
  refusal r joined (serialInput a) a.payload 3 10 2 &&
    refusal r joined (nativeInput f) f.packet.bytes 3 10 2 &&
    refusal r t (serialInput (arrival "b")) (arrival "b").payload 1 3 0 &&
    refusal r t (nativeInput (frame "b")) (frame "b").packet.bytes 1 3 0

end Admission

end Sender

end Wires

end Profile

end UPProtocol
