-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Thm.Profile.Wires.Native

/-!
# Executable ground tests and concrete regressions for `UPProtocol.Thm.Profile.Wires.Native`

Relocated from `UPProtocol.Thm.Profile.Wires.Native` so `UPProtocol/Thm/` holds strictly symbolic parameterized theorems.
-/

namespace UPProtocol

namespace Profile

namespace Wires

namespace Native
open UPProtocol.Wires
open UPProtocol.Wires.E2E
open UPProtocol.Wires.Native
open UPProtocol.Profile.Wires.Rpc

/-- Storage/initialization failures and wrong-extent failures both route to the single
`.nativeShape` counter bin, while writer failures route to `.nativeAgreement`. -/
theorem storage_and_length_share_native_shape :
    profileCounterFor .storage = .nativeShape ∧
    profileCounterFor .length = .nativeShape ∧
    profileCounterFor .writer = .nativeAgreement :=
  ⟨rfl, rfl, rfl⟩

/-- Demonstration native type: one aligned 64-bit scalar. -/
private def demoIdent : Identity := ⟨"Demo", 8, 8, .scalar .u64 1 8, "abi", true⟩

/-- Demonstration agreement on an unprotected route with the given path. -/
private def demoAgr (p : Path) : Agreement :=
  ⟨"demo", demoIdent, demoIdent, 0xf0e2, none, 1, ⟨some 0xf0e2, []⟩, p, none, none⟩

/-- Demonstration profile context with the given reader, writer and service levels. -/
private def demoCtx (r : Nat) (w : Option Nat) (s : Nat) (known : Bool := true) :
    ProfileContext :=
  { record := ⟨profileName, 0xf0e2, none⟩, domain := .rustOnly,
    ports := ⟨r, w, s, some .oneWay, false⟩, addressLimit := 2^64,
    serviceLevelKnown := known, peerWriter := some ⟨demoIdent, 1, none⟩ }

-- With reader B, writer B and a QM service on one-way ports, the effective QM writer fails.
#guard setupNativeProfile (demoCtx 2 (some 2) 0) (demoAgr (.direct ⟨some 2, 2, false, 0⟩)) 0 ==
  some ⟨"demo", "Demo", .insufficientDirectWriter 2 0⟩

-- Reader B, writer B, service A: refused.
#guard setupNativeProfile (demoCtx 2 (some 2) 1) (demoAgr (.direct ⟨some 2, 2, false, 1⟩)) 0 ==
  some ⟨"demo", "Demo", .insufficientDirectWriter 2 1⟩

-- An unknown port writer is not masked by a trust record that states a known level.
#guard setupNativeProfile (demoCtx 2 none 2) (demoAgr (.direct ⟨some 2, 2, false, 2⟩)) 0 ==
  some ⟨"demo", "Demo", .unknownDirectWriter 2⟩

-- An unknown service level is representable and makes the effective level unknown.
#guard setupNativeProfile (demoCtx 2 (some 2) 2 false)
    (demoAgr (.direct ⟨some 2, 2, false, 2⟩)) 0 ==
  some ⟨"demo", "Demo", .unknownDirectWriter 2⟩

-- A further capable writer below the reader lowers the effective level.
#guard setupNativeProfile { demoCtx 2 (some 2) 2 with otherWriters := [some 0] }
    (demoAgr (.direct ⟨some 2, 2, false, 2⟩)) 0 ==
  some ⟨"demo", "Demo", .insufficientDirectWriter 2 0⟩

-- Levels outside QM..D are refused.
#guard setupNativeProfile (demoCtx 7 (some 7) 7) (demoAgr (.direct ⟨some 7, 7, false, 7⟩)) 0 ==
  some ⟨"demo", "Demo", .levelUndeclared 7⟩

-- Consistent equal levels pass.
#guard setupNativeProfile (demoCtx 2 (some 2) 2) (demoAgr (.direct ⟨some 2, 2, false, 2⟩)) 0 ==
  none

-- A trust record that contradicts the port policy is refused.
#guard setupNativeProfile (demoCtx 2 (some 3) 3) (demoAgr (.direct ⟨some 2, 2, false, 2⟩)) 0 ==
  some ⟨"demo", "Demo", .trustInconsistent⟩

-- One checked copy-route transition on an unprotected route with
-- definite 8-byte Values at destination 1024.
private def copyDemo : Agreement := demoAgr (.copy 1024 64 true true)

private def demoFrame (w : Option Writer) : Frame :=
  ⟨⟨List.replicate 8 0, ⟨"pub", 1, 1, 1, 1⟩, none, 0xf0e2, true⟩, 64, 64, w, 1, 8, true, .owned⟩

private def goodWriter : Option Writer := some ⟨demoIdent, 1, none⟩

-- Valid receive: one identifier and one extent comparison, one writer comparison (on acquired
-- metadata), one private pass and check 1, one wire invocation and one Value payload copy.
#guard (assessCopy (demoCtx 2 (some 2) 2) .plain copyDemo (demoFrame goodWriter)).2 == [8]

#guard (assessCopy (demoCtx 2 (some 2) 2) .plain copyDemo (demoFrame goodWriter)).1.probes ==
  { encodingComparisons := 1, extentComparisons := 1, privateAccessChecks := 1,
    writerComparisons := 1, peerComparisons := 1, wireInvocations := 1, valuePayloadCopies := 1,
    payloadCopies := 1 }

private def demoLease :=
  (borrow .plain copyDemo (demoFrame goodWriter) .idle).loan.map Prod.snd

private def demoStore : LeaseStore :=
  demoLease.elim (fun _ => none) (installLease (fun _ => none))

private def demoView (store : LeaseStore) :=
  (receiveCopy store (demoCtx 2 (some 2) 2) .plain copyDemo (demoFrame goodWriter) none
    (fun _ => true)).2

#guard ((demoView demoStore).bind fun v => readImageIn demoStore v [] 0) == some ⟨.u64, 0⟩

#guard (demoView (fun _ => none)).isNone

#guard [true,false].all fun imm =>
  demoLease.any fun l => (demoView demoStore).any fun v =>
    let next := installLease (releaseInStore demoStore v.acquired.key imm) l
    (readImageIn next v [] 0).isNone && (demoView next).isNone

-- Missing writer: refused before any copy, no view, no acquisition, one writer comparison.
#guard match (assessCopy (demoCtx 2 (some 2) 2) .plain copyDemo (demoFrame none)).1.outcome with
  | .error .writer => true
  | _ => false

#guard (assessCopy (demoCtx 2 (some 2) 2) .plain copyDemo (demoFrame none)).2 == []

#guard (assessCopy (demoCtx 2 (some 2) 2) .plain copyDemo (demoFrame none)).1.probes ==
  { encodingComparisons := 1, extentComparisons := 1, writerComparisons := 1 }

#guard (receiveCopy demoStore (demoCtx 2 (some 2) 2) .plain copyDemo (demoFrame none) none
  (fun _ => true)).2.isNone

#guard (acquireCopy (demoCtx 2 (some 2) 2) .plain copyDemo (demoFrame none)).isNone

-- Wrong writer generation: the same pre-copy refusal.
#guard (assessCopy (demoCtx 2 (some 2) 2) .plain copyDemo
  (demoFrame (some ⟨demoIdent, 2, none⟩))).2 == []

-- Disagreement or an incomplete direction declaration cannot hide a secondary writer.
private def ports (dir : Option SharedState) (level : Option Nat) : ProfileContext :=
  {demoCtx 1 (some 1) 1 with ports.direction := dir, otherWriters := [level]}

private def trust (bilat : Bool) := demoAgr (.direct ⟨some 1,1,bilat,1⟩)

#guard (setupNativeProfile (ports (some .oneWay) (some 2)) (trust true) 0).map (·.cause) ==
  some (.twoWayPortLevel 1 (some 1) 1)

#guard (setupNativeProfile (ports none (some 2)) (trust false) 0).isSome

#guard (setupNativeProfile (ports none none) (trust false) 0).isSome

#guard (setupNativeProfile (ports none (some 1)) (trust true) 0).isNone

#guard (setupNativeProfile (ports (some .oneWay) (some 2)) (trust false) 0).isNone

private def racingFrame (src : MetadataSource) : Frame :=
  {demoFrame goodWriter with exclusive := false, records := src}

private def sharedAt (limit : Nat) (safe : Bool) :=
  acquireShared limit ⟨0,4⟩ ⟨4,12⟩ true safe fun src => ⟨racingFrame src,rfl⟩

#guard (sharedAt 15 true).isNone && (sharedAt 16 false).isNone

#guard (sharedAt 24 true).any fun f =>
  let ctx := demoCtx 2 (some 1) 2
  let r := assessCopy ctx .plain copyDemo f
  r.2 == [8] && r.1.probes.payloadCopies == 1 && r.1.probes.peerComparisons == 1 &&
    r.1.verified == some f.packet &&
    !(legalAccessOK ctx (trust false) f)

#guard (sharedAt 24 true).any fun f =>
  let ctx := demoCtx 2 (some 1) 2
  let mismatch := some ({identity := {demoIdent with abi := "other"}, generation := 1} : Writer)
  let before := assessCopy ctx .plain copyDemo {f with writer := mismatch}
  let after := assessCopy {ctx with peerWriter := mismatch} .plain copyDemo f
  before.2 == [] && before.1.charge.map (·.counter) == some .nativeAgreement &&
    after.2 == [] && after.1.probes.payloadCopies == 0 && after.1.probes.peerComparisons == 1 &&
    after.1.probes.wireInvocations == 0 && after.1.verified.isNone &&
    after.1.charge.map (·.counter) == some .nativeAgreement

namespace Enclosing

private def layout : Identity := ⟨"vec",32,1,.scalar .u8 32 32,"abi",true⟩

private def agreement : Agreement :=
  ⟨"upward",layout,layout,0xf0e2,none,1,⟨some 0xf0e2,[]⟩,.copy 1024 32 true true,none,none⟩

private def ctx : ProfileContext :=
  {demoCtx 2 (some 1) 2 with addressLimit := 4096, peerWriter := some ⟨layout,1,none⟩}

private def onShared (src : MetadataSource) : Frame :=
  ⟨⟨List.replicate 32 42,⟨"pub",1,1,1,0x8001⟩,none,0xf0e2,true⟩,
   64,32,ctx.peerWriter,1,32,false,src⟩

private def frameAt (n : Nat) :=
  acquireShared n ⟨0,4⟩ ⟨4,12⟩ true true (fun src => ⟨onShared src,rfl⟩)

private def check (n : Nat) (offset : Option Nat) (accept : Bool) : Bool :=
  (frameAt n).any fun f =>
    (borrow .plain agreement f .idle).loan.any fun l =>
      let store := installLease (fun _ => none) l.2
      let cfg := {ctx with sharedPayloadOffset := offset}
      let t := transition cfg .plain agreement f none (fun _ => true)
      let v := (receiveCopy store cfg .plain agreement f none (fun _ => true)).2
      if accept then
        t.report.outcome.isOk && t.report.probes.payloadCopies == 1 && t.trace == [32] &&
        t.report.verified == some f.packet &&
        v.any fun w => readImageIn store w [] 0 == some ⟨.u8,42⟩
      else
        t.report.charge.map (·.cause) == some .storage && t.report.probes.payloadCopies == 0 &&
        t.report.probes.wireInvocations == 0 && t.report.verified.isNone && t.image.isNone &&
        t.trace.isEmpty && v.isNone

#guard (frameAt 15).isNone

#guard check 16 none false

#guard check 47 none false && check 48 none true

#guard check 48 (some 17) false && check 49 (some 17) true

#guard check 48 (some 0) false && check 48 (some (2^64 - 1)) false

/-- The original 16-byte counterexample yields zero copies, wire calls and views. -/
theorem short_enclosing_refused : check 16 none false = true := by decide +kernel

/-- An exact fit supports a single copy and a lease-checked read of byte 42. -/
theorem exact_enclosing_read : check 48 none true = true := by decide +kernel

end Enclosing

private def svc (n : Nat) : RawSource := ⟨"srv",1,1,1,n⟩

private def planFor (n : Nat) : Plan :=
  let k : RouteKey := ⟨.response,n,none,.explicitNone⟩
  ⟨k,[⟨"svc",svc n,k,.unconfigured⟩],.unconfigured⟩

private def call : UPProtocol.Wires.Rpc.Client :=
  {tenure := ⟨1,9,1⟩, plan := planFor 1, clientID := 42, sent := ⟨0,10⟩, deadline := 100}

private def tie : ResponseTie := ⟨call.tenure,true,true⟩

private def mode := ProfileMode.reply call tie

private def emptyId (align : Nat) : Identity := ⟨"empty",0,align,.empty,"abi",true⟩

private def contextAt (align : Nat) : ProfileContext :=
  {demoCtx 1 (some 1) 1 with addressLimit := 256, peerWriter := some ⟨emptyId align,1,none⟩}

private def direct : Path := .direct ⟨some 1,1,false,1⟩

private def agreed (align : Nat) (path : Path) : Agreement :=
  let i := emptyId align
  {demoAgr path with expected := i, built := i, release := some ⟨i,0xf0e2,[],"e2e-native-v1"⟩}

/-- Empty payload copies still require a private destination outside the record allocation. -/
private def emptyCopy (addr cap : Nat) : Bool :=
  let ctx := contextAt 1
  let a := agreed 1 (.copy addr cap true true)
  let make := fun src : MetadataSource => Frame.mk
    ⟨[],⟨"pub",1,1,1,0x8001⟩,none,0xf0e2,true⟩ 64 0 ctx.peerWriter 1 0 false src
  (acquireShared 16 ⟨0,4⟩ ⟨4,12⟩ true true (fun src => ⟨make src,rfl⟩)).any fun f =>
    (transition ctx .plain a f none (fun _ => true)).report.outcome.isOk

#guard !emptyCopy 48 0 && !emptyCopy 48 1 && !emptyCopy 49 0 &&
       !emptyCopy 64 0 && emptyCopy 96 0

private def replyFrame (align base : Nat) (control := false) : Frame :=
  let a := agreed align direct
  let id := (deriveID call.plan.key (svc 1)).getD 0
  let r : Reply := if control then ⟨id,42,call.sent,3,.aborted,2⟩ else ⟨id,42,call.sent,0,.ok,0⟩
  let bs := (Native.emitReply a r (if control then none else some [])).toOption.getD []
  let pkt := UPProtocol.Wires.Rpc.Packet.mk bs (svc 1) (some (if control then 10 else 0))
    0xf0e2 true
  ⟨pkt,base,bs.length,if control then none else (contextAt align).peerWriter,3,bs.length,true,
    .owned⟩

private def accessAt (align base : Nat) (path : Path) :=
  assessProfile (contextAt align) mode (agreed align path) (replyFrame align base)
    (some 99) (fun _ => true) (some 98) (some 10)

private def denied (align base : Nat) (path : Path) : Bool :=
  let r := accessAt align base path
  r.charge.map (·.cause) == some .storage && r.probes.wireInvocations == 0 &&
    r.completion.isNone && r.verified.isNone

#guard denied 16 208 direct && denied 64 192 direct && denied 16 0 direct

#guard denied 16 64 (.copy 208 48 true true) && denied 64 64 (.copy 192 64 true true)

#guard (accessAt 16 192 direct).completion == some (.value .responseValue)

#guard (accessAt 16 64 (.copy 192 48 true true)).completion == some (.value .responseValue)

#guard !(legalAccessOK (contextAt 16) (agreed 16 direct)
  {replyFrame 16 256 with packet.bytes := [],capacity := 0})

#guard pathChecks (contextAt 16) (agreed 16 (.copy 256 0 true true)) 0 ==
  some (.addressRange 256)

private def tiePath := agreed 16 (.copy 208 48 true true)

#guard (receiveCopy demoStore (contextAt 16) mode tiePath (replyFrame 16 64)
    (some 99) (fun _ => true) (some 98) (some 10)).2.isNone

#guard
  let r := assessProfile {contextAt 16 with peerWriter := none} mode tiePath
    (replyFrame 16 64 true) (some 99) (fun _ => true) none (some 0)
  r.probes.peerComparisons == 0 && r.probes.payloadCopies == 1 &&
    r.completion == some (.advisory 2)

#guard
  let r := assessProfile {contextAt 16 with peerWriter := none} mode tiePath
    (replyFrame 16 64) (some 99) (fun _ => true) none (some 0)
  r.probes.peerComparisons == 1 && r.probes.payloadCopies == 1 &&
    r.charge.map (·.counter) == some .nativeAgreement && r.probes.wireInvocations == 0 &&
    r.completion.isNone

private def timed (c : UPProtocol.Wires.Rpc.Client) (created ttl : Option Nat) :=
  assessProfile (contextAt 16) (.reply c tie) (agreed 16 direct) (replyFrame 16 64)
    (some 99) (fun _ => true) created ttl

#guard [(some 88,some 10),(none,some 10),(some 88,none),(none,none)].all fun age =>
  let r := timed call age.1 age.2
  r.gates == [.membership,.time] && r.client.any (·.call.openCall) &&
    r.completion.isNone && r.probes.wireInvocations == 0

#guard (timed call none (some 0)).completion == some (.value .responseValue)

#guard (timed {call with deadline := 98} none none).client.any (!·.call.openCall)

#guard [{call with openCall := false},{call with tenure := ⟨1,10,2⟩}].all fun c =>
  let r := timed c none none
  r.tieDebit == some .late && r.charge.isNone && r.gates.isEmpty && r.completion.isNone

-- Post a genuine native shape refusal to a different, also valid plan first.
private def actualCharge : Option ProfileCharge :=
  let f := replyFrame 16 64
  let t := transition (contextAt 16) mode tiePath f (some 99) (fun _ => true)
    (some 98) (some 10)
  transitionCharge (contextAt 16) mode tiePath f (some 99) (fun _ => true)
    (some 98) (some 10) .stable t rfl

#guard (validate (planFor 1)).isOk && (validate (planFor 2)).isOk && actualCharge.any fun c =>
  let other := some (planFor 2)
  let origin := some (planFor 1)
  let h := ({} : ProfileCustodyHistory).post c.frame other c.route c
  let d := (h.post c.frame origin c.route c).post c.frame origin c.route c
  !h.charged c.frame && d.count origin c.route .nativeShape == 1 &&
    d.count other c.route .nativeShape == 0 && d.posted.length == 1

/-- Regression on the checked-in counterexample: with a valid frame writer and only the
peer ABI changed, both `assessCopy` and `assessRoute` refuse before any copy with zero copy
passes, no payload copy and the same agreement counter. -/
theorem cp10_peer_mismatch_zero_copy_regression :
    (sharedAt 24 true).any (fun f =>
      let ctx := demoCtx 2 (some 1) 2
      let mismatch :=
        some ({identity := {demoIdent with abi := "other"}, generation := 1} : Writer)
      let copyRes := assessCopy {ctx with peerWriter := mismatch} .plain copyDemo f
      let routeRes := assessRoute {ctx with peerWriter := mismatch} .plain copyDemo f none
        (fun _ => true)
      copyRes.2 == [] && routeRes.2 == [] && routeRes.1.probes.payloadCopies == 0 &&
        routeRes.1.probes.peerComparisons == 1 && routeRes.1.verified.isNone &&
        routeRes.1.charge.map (·.counter) == some .nativeAgreement) = true := by
  decide +kernel

/-- A frame of the next storage generation on the same copy route. -/
private def nextFrame : Frame := { demoFrame goodWriter with generation := 2 }

private def leaseOf (f : Frame) : Option Lease := (borrow .plain copyDemo f .idle).loan.map Prod.snd

private def checkedReceive (hist : ProfileCustodyHistory) (l : Lease) (f : Frame)
    (ctx : ProfileContext := demoCtx 2 (some 2) 2) :=
  receiveCopyChecked hist l ctx .plain copyDemo f none (fun _ => true)

/-- (`B2`) End-to-end checked copy-route regression through the public checked path. From the
empty custody history the first frame is copied once, its lease installed exclusively and its
view read. A next-generation frame on the same copy route is then refused before any copy while
the first lease is held, and still refused after a deferred return; after an immediate return it
is copied, installed and read. A peer ABI mismatch is refused with zero copy passes. The leases
here are supplied by the Wires-level `borrow`, which models its own separate copy pass, so this
regression accounts only for the checked call given a lease; `issued_receive_regression` accounts
for the whole receive, lease issuance included. -/
theorem checked_receive_regression :
    (leaseOf (demoFrame goodWriter)).any (fun l1 => (leaseOf nextFrame).any fun l2 =>
      let first := checkedReceive {} l1 (demoFrame goodWriter)
      first.2.1 == [8] &&
      first.2.2.any (fun (h, v) =>
        (readImageIn h.leases v [] 0) == some ⟨.u64, 0⟩ &&
        let held := checkedReceive h l2 nextFrame
        let deferred := { h with leases := releaseInStore h.leases l1.identity false
                                 liveDest := dropLive h.liveDest l1.identity false }
        let returned := { h with leases := releaseInStore h.leases l1.identity true
                                 liveDest := dropLive h.liveDest l1.identity true }
        held.2.1 == [] && held.2.2.isNone &&
        (checkedReceive deferred l2 nextFrame).2.1 == [] &&
        (checkedReceive deferred l2 nextFrame).2.2.isNone &&
        (checkedReceive returned l2 nextFrame).2.1 == [8] &&
        (checkedReceive returned l2 nextFrame).2.2.any (fun (h', v') =>
          readImageIn h'.leases v' [] 0 == some ⟨.u64, 0⟩)) &&
      let mismatch := some ({identity := {demoIdent with abi := "other"}, generation := 1} :
        Writer)
      let refused := checkedReceive {} l1 (demoFrame goodWriter)
        { demoCtx 2 (some 2) 2 with peerWriter := mismatch }
      refused.2.1 == [] && refused.2.2.isNone) = true := by
  decide +kernel

private def issuedReceive (hist : ProfileCustodyHistory) (f : Frame)
    (ctx : ProfileContext := demoCtx 2 (some 2) 2) :=
  receiveCopyIssued hist ctx .plain copyDemo f none (fun _ => true)

/-- End-to-end lease-issuing copy-route regression, with no pre-borrowed lease and
no `borrow`. From the empty custody history the first frame is copied once (trace `[8]`), and that
single pass is the whole receive: its held lease is issued from the checked image and installed
exclusively, and its view reads. A next-generation frame on the same copy route makes zero passes
while the first lease is held and after a deferred return; after an immediate return it is copied
once, issued, installed and read. A peer ABI mismatch makes zero passes and issues nothing. -/
theorem issued_receive_regression :
    (let first := issuedReceive {} (demoFrame goodWriter)
     first.2.1 == [8] &&
     first.2.2.any (fun (h, v) =>
       let k := v.acquired.key
       (readImageIn h.leases v [] 0) == some ⟨.u64, 0⟩ &&
       (h.leases k).any (fun l => l.owner == .held && l.bytes == v.acquired.image) &&
       let held := issuedReceive h nextFrame
       let deferred := { h with leases := releaseInStore h.leases k false
                                liveDest := dropLive h.liveDest k false }
       let returned := { h with leases := releaseInStore h.leases k true
                                liveDest := dropLive h.liveDest k true }
       held.2.1 == [] && held.2.2.isNone &&
       (issuedReceive deferred nextFrame).2.1 == [] &&
       (issuedReceive deferred nextFrame).2.2.isNone &&
       (issuedReceive returned nextFrame).2.1 == [8] &&
       (issuedReceive returned nextFrame).2.2.any (fun (h', v') =>
         readImageIn h'.leases v' [] 0 == some ⟨.u64, 0⟩)) &&
     let mismatch := some ({identity := {demoIdent with abi := "other"}, generation := 1} :
       Writer)
     let refused := issuedReceive {} (demoFrame goodWriter)
       { demoCtx 2 (some 2) 2 with peerWriter := mismatch }
     refused.2.1 == [] && refused.2.2.isNone) = true := by
  decide +kernel

/-- Lease-issuance refusal regression, with no `borrow`. A post-copy check-1 refusal
(`.unstable` copy) makes its single pass (`[8]`) and its checked acquisition holds the image, but
the acquisition's verdict is a refusal, so `acquiredLease` issues nothing and the receive returns
no view or custody history. From the accepted acquisition of the valid frame the lease is issued,
and the neutral judged issuer refuses each of these four substitutions of its inputs: an image of a
non-admitted extent (9 bytes or 3 bytes against the 8-byte extent), an identity backed by a foreign
destination and missing writer evidence. A same-length plain replacement with matching writer
evidence is not among them: it stays issuable at the Wires layer, exactly as through `borrow` with
a crafted frame, and a profile view never reads lease bytes. -/
theorem issued_refusal_regression :
    (let ctx := demoCtx 2 (some 2) 2
     let unstable := receiveCopyIssued {} ctx .plain copyDemo (demoFrame goodWriter) none
       (fun _ => true) none none .unstable
     unstable.2.1 == [8] && unstable.2.2.isNone &&
     (acquireCopyChecked [] ctx .plain copyDemo (demoFrame goodWriter) none (fun _ => true)
        none none .unstable).any (fun x => x.verdict.toOption.isNone && (acquiredLease x).isNone) &&
     (acquireCopyChecked [] ctx .plain copyDemo (demoFrame goodWriter)).any fun x =>
       (acquiredLease x).isSome &&
       (issueJudged .plain copyDemo x.key x.control x.writer (List.replicate 9 0)).isNone &&
       (issueJudged .plain copyDemo x.key x.control x.writer [99, 0, 0]).isNone &&
       (issueJudged .plain copyDemo { x.key with backing := 2048 } x.control x.writer
         x.image).isNone &&
       (issueJudged .plain copyDemo x.key x.control none x.image).isNone) = true := by
  decide +kernel

/-- Equal-extent peer refusal on the checked lease-issuing receive. A response with
`P = E = H = 48` on a copy route (`tiePath`) is classified `.tie`, not a definite Value, so the
pre-copy peer comparison does not apply. With an empty custody history and a missing peer
fingerprint, the checked transition stages the 48-byte private header in its single pass
(trace `[48]`, one header staging), the header selects the Value branch, and judgement then
refuses the absent peer (one peer comparison, a `nativeAgreement` charge, no completion). No
lease, view or custody history is returned. -/
theorem issued_tie_peer_header_pass :
    (let r := receiveCopyIssued {} { contextAt 16 with peerWriter := none } mode tiePath
       (replyFrame 16 64) (some 99) (fun _ => true) none (some 0)
     r.2.1 == [48] && r.2.2.isNone && r.1.probes.headerStaging == 1 &&
       r.1.probes.peerComparisons == 1 && r.1.probes.valuePayloadCopies == 0 &&
       r.1.charge.map (·.counter) == some .nativeAgreement && r.1.completion.isNone) = true := by
  decide +kernel

/-- Destination refusal regression of the judged issuer, with no
`borrow`. The plain demo agreement at destination 1024 with capacity 0 and an
8-byte zero image under the demo identity, control data and matching writer, issues nothing, and
neither does an undersized capacity of 4 bytes, an unreserved and unstable destination, a
destination at address 0, or an unconfigured `.copy 0 0 false false` route with an empty image.
On the unprotected route an absent payload and a foreign identifier also
issue nothing. The checked receive on the zero-capacity agreement is refused before the copy
(trace `[]`, no view). The valid demo agreement still issues the held lease, which records the
destination interval `(1024, 64)` holding its 8 bytes. -/
theorem issued_capacity_regression :
    (let k : Key := ⟨64, 1, 1024⟩
     let pkt := (demoFrame goodWriter).packet
     let img := List.replicate 8 0
     (issueJudged .plain (demoAgr (.copy 1024 0 true true)) k pkt goodWriter img).isNone &&
     (issueJudged .plain (demoAgr (.copy 1024 4 true true)) k pkt goodWriter img).isNone &&
     (issueJudged .plain (demoAgr (.copy 1024 64 false false)) k pkt goodWriter img).isNone &&
     (issueJudged .plain (demoAgr (.copy 0 64 true true)) { k with backing := 0 } pkt goodWriter
       img).isNone &&
     (issueJudged .plain (demoAgr (.copy 0 0 false false)) { k with backing := 0 } pkt goodWriter
       []).isNone &&
     (issueJudged .plain copyDemo k { pkt with present := false } goodWriter img).isNone &&
     (issueJudged .plain copyDemo k { pkt with encoding := 0xf0e3 } goodWriter img).isNone &&
     (let zero := receiveCopyIssued {} (demoCtx 2 (some 2) 2) .plain
        (demoAgr (.copy 1024 0 true true)) (demoFrame goodWriter) none (fun _ => true)
      zero.2.1 == [] && zero.2.2.isNone) &&
     (issueJudged .plain copyDemo k pkt goodWriter img).any fun l =>
       l.destination == some (1024, 64) && l.bytes.length == 8 && l.owner == .held) = true := by
  decide +kernel

private def emptyFrame : Frame :=
  ⟨⟨[], ⟨"pub", 1, 1, 1, 1⟩, none, 0xf0e2, true⟩, 64, 8, some ⟨emptyId 16, 1, none⟩, 1, 8, true,
    .owned⟩

/-- Completeness witnesses on two further routes, with no `borrow`.
On the protected reply copy route `.copy 192 48` an accepted equal-extent response makes its one
48-byte pass, completes the call, issues its held lease from the checked image and installs one
live destination; its view is returned. A valid empty Value of a zero-size type on a plain copy
route whose destination has capacity 0 passes profile setup, makes its single (empty) pass and
issues an empty lease: issuance requires the image to fit the capacity, not a positive capacity. -/
theorem issued_completeness_regression :
    (let r := receiveCopyIssued {} (contextAt 16) mode (agreed 16 (.copy 192 48 true true))
       (replyFrame 16 64) (some 99) (fun _ => true) (some 98) (some 10)
     r.2.1 == [48] && r.1.completion.isSome && r.1.probes.headerStaging == 1 &&
     r.2.2.any (fun (h, v) =>
       (h.leases v.acquired.key).any (fun l => l.owner == .held && l.bytes == v.acquired.image) &&
       h.liveDest.length == 1) &&
     let e := receiveCopyIssued {} (contextAt 16) .plain (agreed 16 (.copy 208 0 true true))
       emptyFrame none (fun _ => true)
     e.2.1 == [0] && e.2.2.any (fun (h, v) =>
       (h.leases v.acquired.key).any (fun l => l.owner == .held && l.bytes == []))) = true := by
  decide +kernel

#guard (sharedAt 128 true).any fun f =>
  let ctx := demoCtx 2 (some 2) 2
  !backingFree ctx f 48 8 && !backingFree ctx f 128 8 && backingFree ctx f 176 8

#guard let x : Arrival := ⟨{}, demoCtx 2 (some 2) 2, .plain, copyDemo, demoFrame none,
         none, true, none, none, .stable, 1⟩
       (chargeChecked x).any fun d =>
         d.detail.counter == .nativeAgreement && (postChecked (postChecked [] x d) x d).length == 1

#guard let x : Arrival := ⟨{}, demoCtx 2 (some 2) 2, .plain, copyDemo, demoFrame none,
         none, true, none, none, .stable, 1⟩
       let y := { x with agreement.route := "other" }
       let z := { x with frame.base := 0, frame.generation := 0 }
       let w := { z with arrivalId := 2 }
       (chargeChecked x).any fun dx => (chargeChecked y).any fun dy =>
         (chargeChecked z).any fun dz => (chargeChecked w).any fun dw =>
           let xs := postChecked (postChecked [] x dx) y dy
           let zs := postChecked (postChecked xs z dz) w dw
           xs.length == 2 && zs.length == 4 && (postChecked zs z dz).length == 4

end Native

end Wires

end Profile

end UPProtocol
