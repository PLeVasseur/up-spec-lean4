import UPProtocol.Spec.Profile.Execution.Clock
import UPProtocol.Spec.Execution.Rpc
import UPProtocol.Spec.Profile.Wires.Rpc
import UPProtocol.Spec.Profile.Wires.Serialized
import UPProtocol.Spec.Profile.Wires.Native
import UPProtocol.Spec.Profile.Wires.Sender
import UPProtocol.Spec.Profile.Wires.Identity
import UPProtocol.Spec.Wires.Protobuf

/-!
# Profile Execution RPC: clocks, tenure tie, wire age, ledger, server admission & leases

The external entry is stepProfile. A deadline sample closes due calls before the next event.
Timers cannot preempt a still-pending acceptance at equality. Other terminal events at equality
compete in trace order. Calls are serialized at claim granularity. Binding setup supplies the
method's sender plan, admitted numbers and request tag. The execution model consumes a retained
copy after envelope and metadata admission, and never posts the wire charge a second time.

Advisories are immediate caller outputs. Terminal observation includes its accompanying reason.
Abandonment consumes the lease in the same transition. Observation and cleanup do not.

## Main definitions

`ClockSample`, `RefusalKind`, `AdmissionFailure`, `ResponseVerdict`, `PayloadFailure`,
`ArrivalEvidence`, `Composition.setupIssue`, `TimeoutDiagnostic`, `ExpiryCause`, `ProfileSlot`,
`LocalFailure`, `tupleMismatch`, `tupleIssue`, `setupResponseRoute`, `IngressCounters`,
`FaultCause`, `ServerRequest`, `ServerAdmitVerdict`, `ServerReply`, `serverCheck`,
`Receiver.admitsSource`, `requestTimeCheck`,
`screenServer`, `ProfileSystem`, `ProfileSystem.freshAnswerId`, `addAnswer`, `ProfileAction`,
`ProfileEvent`, `deliverIngress`, `serverAdmit`, `stepProfile`, `checkedReplyState`,
`stepInstant`, `runProfile`.

## Main theorems

See `UPProtocol.Thm.Profile.Execution.Rpc`.

## up-spec References

* `safety/requirements/up-rust/up-l2/api/rpc-response-admission-and-outcomes.adoc`
* `safety/requirements/up-rust/up-l2/api/rpc-deadlines-and-correlation.adoc`
* `safety/requirements/up-rust/up-l2/api/rpc-server-requests.adoc`
* `safety/requirements/up-rust/up-l2/api/rpc-server-refusals-and-sets.adoc`
* `safety/requirements/up-rust/up-l2/api/rpc-response-checks.adoc`
* `safety/requirements/up-rust/up-l1/runtime/allocation-waits-clocks-and-qos.adoc`
* `safety/requirements/up-rust/up-l1/runtime/bounded-work-and-waits.adoc`
* `safety/requirements/up-rust/up-l1/route-observation/ttl-judgement-and-rounding.adoc`
* `safety/requirements/up-rust/up-l1/route-observation/loss-counting-and-reports.adoc`
* `safety/requirements/up-rust/up-l1/wires/e2e/server-refusal-answers.adoc`
* `safety/requirements/up-rust/up-l1/wires/e2e/refusals-and-unprotected.adoc`
* `safety/requirements/up-rust/up-l1/runtime/lease-drops.adoc`
* `safety/requirements/up-rust/up-l1/wires/e2e/sender-membership-refusals.adoc`
* `safety/requirements/up-rust/up-l1/wires/e2e/receiving-declarations.adoc`
* `safety/requirements/up-rust/up-l1/integrity/integrity-levels-and-views.adoc`
* `safety/requirements/up-rust/up-l1/wires/e2e-native-profile-v1.adoc`
* `up-l1/wires/e2e-profile-v1/common-header-and-crc.adoc`
* `basics/uattributes.adoc` (`dsn~up-attributes-id~3`)
-/

namespace UPProtocol.Profile.Execution.Rpc

open UPProtocol.Execution
open UPProtocol.Execution.Rpc

/-- Source of the wall reading used for a response's own age (message-TTL) check. -/
inductive AgeRead where
  /-- The age check uses the same wall sample as the step's call-deadline read. -/
  | sameAsDeadline
  /-- The age check made its own wall read (`none` = that read failed), independent of the
  call-deadline read. -/
  | separate (wall : Option Nat)
  deriving DecidableEq, Repr

/-! ## Profile 1 closed wire ranges -/

/-- The seven named E2E profile 1 wire refusal kinds (byte 32, values 1 through 7,
`req~wire-e2e-common-refusal-kind-range~1`). -/
inductive RefusalKind where
  /-- Kind 1: `stale`. -/
  | stale
  /-- Kind 2: `repeat`. -/
  | repeated
  /-- Kind 3: `out of window`. -/
  | outOfWindow
  /-- Kind 4: `below the floor`. -/
  | belowFloor
  /-- Kind 5: `contended`. -/
  | contended
  /-- Kind 6: `retired`. -/
  | retired
  /-- Kind 7: `older`. -/
  | older
  deriving DecidableEq, Repr

/-- Byte-32 encoding of a refusal kind. -/
def RefusalKind.toNat : RefusalKind → Nat
  | .stale => 1
  | .repeated => 2
  | .outOfWindow => 3
  | .belowFloor => 4
  | .contended => 5
  | .retired => 6
  | .older => 7

/-- Checked decoding of byte 32: only 1 through 7 name a refusal kind. -/
def RefusalKind.ofNat? : Nat → Option RefusalKind
  | 1 => some .stale
  | 2 => some .repeated
  | 3 => some .outOfWindow
  | 4 => some .belowFloor
  | 5 => some .contended
  | 6 => some .retired
  | 7 => some .older
  | _ => none

/-- Wire-assigned class of a refusal answer (result 2 = final, result 3 = advisory). -/
inductive RefusalClass where
  /-- Result 2: terminal final refusal. -/
  | final
  /-- Result 3: non-terminal advisory refusal. -/
  | advisory
  deriving DecidableEq, Repr

/-- Valid E2E refusal kind tags: exactly the seven defined kinds 1 through 7. -/
def validRefusalKind (k : Nat) : Bool := (RefusalKind.ofNat? k).isSome

/-- Profile 1 admits only status values 0 through 16 (`req~wire-e2e-common-status-range~1`). -/
def validProtectedStatus (c : RawCode) : Bool := 0 ≤ c.toInt && c.toInt ≤ 16

/-! ## Client arrival evidence and verdicts -/

open UPProtocol.Wires.E2E
open UPProtocol.Wires

/-- Correlation is either unbound or bound to this entire pair. -/
structure PeerTie where
  /-- Full peer identity. -/
  identity : Uri
  /-- Peer incarnation in that identity. -/
  incarnation : Nat
  deriving DecidableEq, Repr

/-- Boundary for adapters with separate optional fields. A half pair is invalid. -/
def parsePeer (id : Option Uri) (inc : Option Nat) : Except UCode (Option PeerTie) :=
  match id, inc with
  | none, none => .ok none
  | some u, some n => .ok (some ⟨u, n⟩)
  | _, _ => .error .invalidArgument

/-- The wire tag is separate from the UUID used for message correlation. -/
structure RequestTag where
  /-- Client Data-ID. -/
  client : Nat
  /-- Counter and complete incarnation. -/
  sent : Stamp
  deriving DecidableEq, Repr

open UPProtocol.Profile.Wires.Native (ProfileContext legalAccessOK recordChecks pathChecks)

/-- The route owns the codec, physical extent policy and detail grammars. The incoming
packet can supply reader availability but cannot replace any part of this declaration. -/
inductive Composition where
  /-- The complete serialized descriptor, including the checked decoder. -/
  | serialized (d : Serialized.Composition UPProtocol.Wires.Bytes)
  /-- Released native layout including its meaningful spans. -/
  | native (agreement : Native.Agreement) (ctx : ProfileContext)
      (setup : Native.setup agreement 48 = none)

/-- Encoding declared by the selected wire. -/
def Composition.encoding : Composition → Nat
  | .serialized d => d.outer
  | .native a .. => a.encoding

/-- Full profile setup of a native response composition on its exact context, agreement and
48-byte header. The neutral setup is already proved by the composition, so the remaining
profile record, port and path checks decide. This equals `setupNativeProfile` (see
`setupIssue_eq_setupNativeProfile`). A failure keeps its typed cause, for example a direct
writer below the reader level or an identifier outside the private-use range
(`req~ssr-integrity-lower-writer-refused~1`, `req~ssr-e2e-native-identifier-refused~1`). -/
def Composition.setupIssue :
    Composition → Option UPProtocol.Profile.Wires.Native.ProfileSetupIssue
  | .serialized _ => none
  | .native a ctx _ =>
    let bad := UPProtocol.Profile.Wires.Native.ProfileSetupIssue.mk a.route a.expected.typeID
    match recordChecks ctx a 48 with
    | some c => some (bad c)
    | none => (pathChecks ctx a 48).map bad

/-- Validate the installed response codec before the first request is submitted. A native
composition is ready only when its complete profile setup succeeds. -/
def Composition.responseReady : Composition → Bool
  | .serialized d => d.kind == .response && Serialized.setup d
  | c@(.native ..) => c.setupIssue.isNone

/-- The plain method fixes its decoder before arrival. The serialized identifier is a
`Basics.Id16`, so a value outside `0x0000`..`0xFFFF` is unrepresentable
(`dsn~up-attributes-payload-encoding-id-range~1`). -/
inductive PlainWire where
  /-- Serialized inner value and its assigned 16-bit identifier. -/
  | serialized (encoding : Basics.Id16)
  /-- Plain native layout, access limits and peer agreement. -/
  | native (agreement : Native.Agreement) (ctx : ProfileContext)
  deriving DecidableEq, Repr

/-- Plain identifier from the selected method, as a raw number. -/
def PlainWire.encoding : PlainWire → Nat
  | .serialized n => n.val
  | .native a _ => a.encoding

/-- Checked serialized selection from a raw identifier. A value above `0xFFFF` is refused
without wrapping, truncation or clamping (`req~uattributes-data-model-proto-read-width~2`). -/
def PlainWire.serialized? (n : Nat) : Option PlainWire :=
  if h : n < 65536 then some (.serialized ⟨n, h⟩) else none

/-- One acquired payload. Presence is represented by Option, never by a length test. -/
inductive Payload where
  /-- Physical bytes and decoder result, or reader availability for a live checked codec. -/
  | serialized (encoding : Nat) (bytes : UPProtocol.Wires.Bytes) (decoded : Bool)
  /-- The actual judged frame and retained check-4 evidence, including private-copy checks. -/
  | native (frame : Native.Frame) (checks : UPProtocol.Profile.Wires.Native.ValueEvidence)
  deriving DecidableEq, Repr

/-- Physical encoding, independent of the route. -/
def Payload.encoding : Payload → Nat
  | .serialized n .. => n
  | .native f _ => f.packet.encoding

/-- Read the exact outer image selected for checking. -/
def Payload.bytes : Payload → UPProtocol.Wires.Bytes
  | .serialized _ b _ => b
  | .native f _ => f.packet.bytes

/-- No last-mile payload fabrication on absent native frames. -/
def Payload.present : Payload → Bool
  | .serialized .. => true
  | .native f _ => f.packet.present

/-- Translate structured address components before any local substitution. -/
def rawFields (u : Uri) : RawSource :=
  ⟨u.host, u.service.toNat, u.instanceId.toNat, u.major.toNat, u.resource.toNat⟩

/-- First native failure. A missing checked Value is a shape refusal after wire admission. -/
inductive NativeFailure where
  /-- Access, extent or alignment. -/
  | shape
  /-- Writer identity or ABI. -/
  | agreement
  /-- Incomplete Value evidence on a wire-accepted image. -/
  | unchecked
  deriving DecidableEq, Repr

/-- Access uses the acquired records and the platform limit from the route. A private
image retains the source allocation metadata. The destination is checked independently. -/
def nativeAccess (ctx : ProfileContext) (a : Native.Agreement) (f : Native.Frame)
    (h : Nat) : Bool :=
  (recordChecks ctx a h).isNone && (pathChecks ctx a h).isNone &&
    f.packet.present && legalAccessOK ctx a f

/-- Value addresses must be representable even at zero size. Natural addition cannot wrap.
The acquired writer and independent peer must both agree with this method. -/
def nativeValue (ctx : ProfileContext) (a : Native.Agreement) (f : Native.Frame)
    (h : Nat) : Except NativeFailure Unit := do
  if !f.writer.any (Native.matchesWriter a) || !ctx.peerWriter.any (Native.matchesWriter a) then
    throw .agreement
  let addr := Native.judgedAddress a f
  let inner := addr + Native.offset a h
  if addr == 0 || addr % a.expected.alignment != 0 || inner % a.expected.alignment != 0 ||
      inner >= ctx.addressLimit || addr + Native.extent a h > ctx.addressLimit then throw .shape

/-- Check the physical extent before the branch selector. Only a Value needs alignment
and writer agreement. No evidence bit can override physical access. -/
def nativePreflight (ctx : ProfileContext) (a : Native.Agreement) (f : Native.Frame)
    (_setup : Native.setup a 48 = none) (reply : Bool) : Except NativeFailure Native.Branch := do
  if !nativeAccess ctx a f 48 then throw .shape
  let e := Native.extent a 48
  let some branch := if reply then Native.selectResponse e f.packet.bytes
      else if f.packet.bytes.length == e then some Native.Branch.value else none
    | throw .shape
  if branch == .value then nativeValue ctx a f 48
  return branch

/-- Plain native admission on the same retained frame as the application projection.
Access precedes extent and writer comparison. No protected header is consumed. -/
def plainNative (ctx : ProfileContext) (a : Native.Agreement) (src : Uri) (f : Native.Frame)
    (checks : UPProtocol.Profile.Wires.Native.ValueEvidence) : Option NativeFailure :=
  if f.packet.sender != rawFields src || !nativeAccess ctx a f 0 then some .shape
  else match Native.preflight .plain a f with
    | .error .writer => some .agreement
    | .ok .value =>
      match nativeValue ctx a f 0 with
      | .error why => some why
      | .ok _ => if checks.complete then none else some .unchecked
    | _ => some .shape

/-- The method declaration and checked numerical identity are setup inputs. The tag is
reserved at invocation and recorded before submission. -/
structure Protection where
  /-- Full method owning this declaration, including the service identity. -/
  method : Uri
  /-- Receiving role label bound to the response plan at setup. -/
  role : String := "client"
  /-- Exact response plan for the called method. -/
  plan : Plan
  /-- Admitted server numbers for the method, supplied by route setup. Response identity is
  derived from `plan` on every arrival, so this cached copy cannot refuse a reply. -/
  numbers : Numbers
  /-- Expected echo. -/
  tag : RequestTag
  /-- Immutable selected wire. -/
  wire : Composition

/-- Binding facts that cannot be supplied by an arriving response. -/
structure Binding where
  /-- The binding declares exact transfer counts. -/
  exactReceivers : Bool := false
  /-- Configuration and request tag required on protected calls. -/
  protection : Option Protection := none
  /-- Selected composition of a present plain success. -/
  plain : PlainWire := .serialized 0

/-- Arrival is raw evidence, with no result, refusal cause, membership flag or finality bit.
The envelope, metadata and earlier peer checks are prerequisites to this entry. -/
structure ArrivalEvidence where
  /-- Metadata and candidate application projection, checked against the retained packet. -/
  response : Response
  /-- Response UUIDv7 creation time. -/
  responseCreatedAt : Nat
  /-- The actual payload, including any outer header. -/
  outer : Option Payload
  /-- Raw source before permitted authority completion. -/
  rawSource : Uri := response.source
  /-- Both peer observations, or neither. -/
  peer : Option PeerTie := none
  /-- Independent age read where applicable. -/
  ageRead : AgeRead := .sameAsDeadline
  /-- A failure detected under the active claim, released on a nonterminal check. -/
  lostDuringCheck : Option PeerTie := none
  deriving DecidableEq, Repr

/-- Wall reading for the response's own lifetime. -/
def ArrivalEvidence.ageWall (ev : ArrivalEvidence) (deadlineWall : Option Nat) : Option Nat :=
  match ev.ageRead with
  | .sameAsDeadline => deadlineWall
  | .separate w => w

/-- Admission failures are computed only by the ordered post-tie checks. -/
inductive AdmissionFailure where
  /-- Exact sender not declared. -/
  | membership
  /-- Positive response TTL exceeded. -/
  | wireExpired
  /-- Positive response TTL with a failed age sample. -/
  | wallClockInvalid
  deriving DecidableEq, Repr

/-- Later failures cannot assert a tie, membership or time disposition. -/
inductive PayloadFailure where
  /-- Required plain payload absent. -/
  | missingPayload
  /-- Encoding mismatch or serialized outer extent beyond the deployed ceiling. -/
  | encoding
  /-- Protected native check. -/
  | native (why : NativeFailure)
  /-- Corruption or inconsistent decoder projection. -/
  | wireCorrupt
  /-- Numerical identity checks. -/
  | identityMismatch
  /-- Numerical ID not declared. -/
  | undeclaredId
  /-- Echoed client Data-ID differs. -/
  | misaddressed
  /-- Echoed incarnation differs. -/
  | stale
  /-- Echoed request counter differs. -/
  | wrongCall
  /-- The selected inner decoder rejected its input. -/
  | invalidInput
  /-- A declared reader allocation failed after successful parsing. -/
  | allocationFailed
  /-- Effective status disagreement. -/
  | statusMismatch
  deriving DecidableEq, Repr

/-- Output of the checks, never a caller input. -/
inductive ResponseVerdict where
  /-- Payload or wire refusal. -/
  | refused (cause : PayloadFailure)
  /-- Missing outer protection. -/
  | unprotected
  /-- Verified ordinary success or service failure. -/
  | terminal
  /-- Verified final refusal. -/
  | final (kind : RefusalKind)
  /-- Verified advisory. -/
  | advisory (kind : RefusalKind)
  deriving DecidableEq, Repr

/-- Only a tag projection. Tie, membership, age and the same-copy wire checks precede use. -/
def ResponseVerdict.toNeutral : ResponseVerdict → ArrivalClass
  | .refused .missingPayload => .refused .missingPayload
  | .refused .encoding => .refused .encoding
  | .refused .statusMismatch => .refused .statusMismatch
  | .refused .identityMismatch => .refused .identityMismatch
  | .refused .undeclaredId => .refused .undeclaredID
  | .refused .misaddressed | .refused .stale | .refused .wrongCall => .refused .echoMismatch
  | .refused .invalidInput | .refused .allocationFailed => .refused .failedPrecondition
  | .refused .wireCorrupt => .refused .corrupt
  | .refused (.native _) => .refused .failedPrecondition
  | .unprotected => .refused .unprotected
  | .final k => .finalRefusal k.toNat
  | .advisory k => .advisory k.toNat
  | .terminal => .terminal

/-- Physical bytes converted without narrowing any status. -/
def innerBytes (bs : UPProtocol.Wires.Bytes) : UPProtocol.Execution.Bytes := bs.map UInt8.ofBitVec

/-- Neutral copy uses the same response, creation time and response-age reading.
The serial is local to this single call of wireClass. No age read is taken at zero TTL. -/
def arrivalCopy (ev : ArrivalEvidence) (o : Outer) (wall : Option Nat) (serial : Nat) :
    ResponseCopy :=
  ⟨serial, ev.response, o, some ev.responseCreatedAt,
    if ev.response.ttl == 0 then none else ev.ageWall wall⟩

/-- Decode diagnostics on the retained body only. Unparseable optional details do not
synthesize a status or change the effective outer status. -/
def parsedDetail (body : Option UPProtocol.Execution.Bytes) : Option ReceivedStatus :=
  (body.bind UPProtocol.Wires.Protobuf.status?).map ReceivedStatus.ofBasics

/-- Preserve the checked echo name even though the neutral tag and route bin are shared.
The setup and metadata guards precede this projection on a live response. -/
def PayloadFailure.ofWire : UPProtocol.Wires.Rpc.Failure → PayloadFailure
  | .encoding | .setup => .encoding
  | .wire .identityMismatch | .invalidMetadata => .identityMismatch
  | .wire .undeclaredID => .undeclaredId
  | .misaddressed => .misaddressed
  | .stale => .stale
  | .wrongCall => .wrongCall
  | .outerStatus => .statusMismatch
  | .invalidInput => .invalidInput
  | .allocationFailed => .allocationFailed
  | _ => .wireCorrupt

/-- Compare the candidate projection to the checked value or the selected detail grammar. -/
def checkedBody (ev : ArrivalEvidence) (w : ResponseWire)
    (value : Option UPProtocol.Wires.Bytes) : Except PayloadFailure ResponseWire := do
  let body := value.map innerBytes
  let diagnostic := if ev.response.code.getD 0 == 0 then none else parsedDetail body
  if ev.response.body != body || ev.response.parsed != diagnostic then throw .wireCorrupt
  return w

/-- Only the plan and echo fields are consumed by checkReply. The tie and clocks have
already run. The wire judgment enforces setup, the physical ceiling, integrity, source
binding, ID, echo, status and the reader in order, so a corrupt or oversized frame is never
masked by an unbindable sender and an undeclared Data-ID precedes the identity mismatch
(`req~wire-e2e-corrupt-first~1`, `req~wire-e2e-undeclared-before-mismatch~1`). A crossed
setup cannot supply a substitute ID. Sender identity is bound from the validated plan
inside checkReply, never from the cached `numbers`. -/
def verifySerialized (cfg : Protection) (ev : ArrivalEvidence)
    (d : Serialized.Composition UPProtocol.Wires.Bytes) (pkt : UPProtocol.Wires.Rpc.Packet)
    (available : Bool) : Except PayloadFailure ResponseWire := do
  let c : UPProtocol.Wires.Rpc.Client :=
    { tenure := ⟨cfg.method.resource.toNat,ev.response.reqid,0⟩, deadline := 0
      plan := cfg.plan, clientID := cfg.tag.client, sent := cfg.tag.sent }
  let result := Serialized.checkReply c d pkt available
  match result with
  | .error .encoding | .error .setup => throw .encoding
  | .error (.wire .corrupt) => throw .wireCorrupt
  | _ => pure ()
  let row ← result.mapError PayloadFailure.ofWire
  let control := fun (_ : Unit) =>
    d.controlDetail.bind fun f => Serialized.parse f.codec (pkt.bytes.drop 48)
  match row with
  | .value v => checkedBody ev (.ordinary .ok) (some v)
  | .ordinary st detail => checkedBody ev (.ordinary st) detail
  | .finalRejection k => checkedBody ev (.final .aborted k) (control ())
  | .advisory k => checkedBody ev (.advisory .aborted k) (control ())

/-- Row, body and tag come from this exact present, encoding-matched image. On both paths the
sender identity and its numbers are bound from the validated plan, never from cached `numbers`,
and both judge in the same order: declared-sender membership, ceiling, integrity, then binding
with an undeclared Data-ID ahead of the identity mismatch (`req~wire-e2e-corrupt-first~1`,
`req~wire-e2e-undeclared-before-mismatch~1`). -/
def verifyResponse (cfg : Protection) (ev : ArrivalEvidence) (p : Payload) :
    Except PayloadFailure ResponseWire := do
  match cfg.wire, p with
  | .serialized d, .serialized enc bs available =>
    verifySerialized cfg ev d ⟨bs,rawFields ev.rawSource,ev.response.code,enc,true⟩ available
  | .native a ctx ok, .native f evidence =>
    if f.packet.sender != rawFields ev.rawSource || f.packet.status != ev.response.code then
      throw .wireCorrupt
    let br ← (nativePreflight ctx a f ok true).mapError PayloadFailure.native
    if !E2E.member cfg.plan f.packet.sender then throw .identityMismatch
    let bs := f.packet.bytes
    let row := field bs 29 1
    let value := br == .value
    let covered := if value then Native.meaningful a 48 bs else []
    if !integrity .response bs covered (value == (row == 0)) then throw .wireCorrupt
    let .bound ns := bindSource cfg.plan f.packet.sender |
      throw ((unboundFault cfg.plan (field bs 0 4)).elim .identityMismatch
        fun why => PayloadFailure.ofWire (.wire why))
    if let some why := classifyID ns (field bs 0 4) then
      throw (PayloadFailure.ofWire (.wire why))
    let call : Call := ⟨cfg.tag.client, cfg.tag.sent, f.packet.outer⟩
    if let some why := UPProtocol.Wires.Rpc.checkEcho call bs then
      throw (PayloadFailure.ofWire why)
    if value && !evidence.complete then throw (.native .unchecked)
    let some st := UCode.ofNat? (field bs 30 2) | throw .wireCorrupt
    let k := field bs 32 1
    let w := match row with
      | 0 | 1 => ResponseWire.ordinary st
      | 2 => .final st k
      | _ => .advisory st k
    checkedBody ev w (if value then some covered else none)
  | .native .., _ => throw (.native .shape)
  | _, _ => throw .wireCorrupt

/-- Consume neutral wire admission on this copy. Undefined kinds cannot become controls. -/
def checkedRow (r : Request) (copy : ResponseCopy) (w : ResponseWire) : ResponseVerdict :=
  match wireClass r copy w with
  | .terminal => .terminal
  | .finalRefusal n => ((RefusalKind.ofNat? n).map .final).getD (.refused .wireCorrupt)
  | .advisory n => ((RefusalKind.ofNat? n).map .advisory).getD (.refused .wireCorrupt)
  | .refused .missingPayload => .refused .missingPayload
  | .refused .encoding => .refused .encoding
  | .refused .statusMismatch => .refused .statusMismatch
  | .refused .unprotected => .unprotected
  | .refused _ => .refused .wireCorrupt

/-- Outer absence and wrong encoding stop before reading a single header field.
The profile uses only the declaration captured before request handoff. -/
def checkProtected (cfg : Protection) (r : Request) (ev : ArrivalEvidence)
    (wall : Option Nat) : ResponseVerdict :=
  match ev.outer with
  | none => .unprotected
  | some p =>
    if !p.present || p.encoding != cfg.wire.encoding then .unprotected
    else match verifyResponse cfg ev p with
      | .error cause => .refused cause
      | .ok w => checkedRow r (arrivalCopy ev .header wall 0) w

/-- Non-OK completes before payload work, on the status alone: an absent payload or an
undeclared encoding never refuses it (`req~rpc-nonprotected-error-admission~1`). Its diagnostic
projection must be the one read from the retained body, as on the protected path
(`checkedBody`): a projection that the body does not carry is refused as corrupt, never trusted.
Permitted absence invokes no decoder. -/
def checkPlain (binding : Binding) (r : Request) (ev : ArrivalEvidence)
    (wall : Option Nat) : ResponseVerdict :=
  if ev.response.code.getD 0 != 0 then
    if ev.response.parsed == parsedDetail ev.response.body then .terminal
    else .refused .wireCorrupt
  else match ev.outer.filter Payload.present with
    | none => checkedRow r (arrivalCopy ev .absent wall 0) .unchecked
    | some p =>
      let accept := fun bytes =>
        if ev.response.body == some (innerBytes bytes) then
          checkedRow r (arrivalCopy ev .plain wall 0) .plainChecked
        else ResponseVerdict.refused .wireCorrupt
      if p.encoding != binding.plain.encoding then .refused .encoding
      else match binding.plain, p with
        | .serialized _, .serialized _ bytes true => accept bytes
        | .native a ctx, .native f checks =>
          match plainNative ctx a ev.rawSource f checks with
          | some why => .refused (.native why)
          | none => accept f.packet.bytes
        | .native .., _ => .refused (.native .shape)
        | _, _ => .refused .wireCorrupt

/-! ## Call slots -/

/-- Ordinary refusal recorded inside a tied call slot separately from verified advisories. -/
inductive OrdinaryRefusal where
  /-- Pre-wire or wire refusal cause (NEVER peer tenure-tie mismatch). -/
  | preWire (cause : AdmissionFailure)
  /-- Payload or wire refusal at the later gate. -/
  | payload (cause : PayloadFailure)
  /-- Unprotected response refusal. -/
  | unprotected (code : RawCode)
  deriving DecidableEq, Repr

/-- Refusal diagnostic named by an expiry: the last verified advisory ahead of any ordinary
refusal (`req~ssr-rpc-ttl-end-names-advisory~2`), else the latest ordinary tied refusal
(`req~ssr-rpc-ttl-end-names-last-refusal~3`), else expiry alone. The same diagnostic is computed
for both expiry paths; the expiry cause is recorded separately as `ExpiryCause`. -/
inductive TimeoutDiagnostic where
  /-- Last verified result-3 advisory kind. -/
  | verifiedAdvisory (kind : Nat)
  /-- Last ordinary admission, payload or unprotected refusal. -/
  | ordinaryRefusal (cause : OrdinaryRefusal)
  /-- Expiry with no prior refusal. -/
  | deadline
  deriving DecidableEq, Repr

/-- Why a pending call ended with expiry. -/
inductive ExpiryCause where
  /-- Still pending strictly after the logical deadline (`D < wall`). -/
  | deadlinePassed
  /-- Still pending when a required deadline-clock read failed. -/
  | clockReadFailed
  deriving DecidableEq, Repr

/-- Profile terminal delivery carrying exact signed `RawCode`, matched and mismatched diagnostics,
and optional verified final refusal kind. -/
structure ProfileDelivery where
  /-- Exact signed completion status (`0` = OK; plain routes retain unknown signed codes). -/
  code : RawCode
  /-- Optional payload or diagnostic bytes. -/
  bytes : Option UPProtocol.Execution.Bytes := none
  /-- Optional matched diagnostic status (`d.code = code`). -/
  details : Option ReceivedStatus := none
  /-- Optional mismatched diagnostic status exposed only as diagnostics (`d.code ≠ code`). -/
  mismatchedDetails : Option ReceivedStatus := none
  /-- Named E2E refusal kind (1–7) for verified result-2 final rejections. -/
  finalRefusalKind : Option Nat := none
  deriving DecidableEq, Repr

/-- Construct a profile delivery for a canonical `UCode`. -/
def ProfileDelivery.ofUCode (c : UCode) : ProfileDelivery := { code := RawCode.ofUCode c }

/-- Profile terminal state. -/
inductive ProfileEnd where
  /-- Completed with a delivery. -/
  | delivered (d : ProfileDelivery)
  /-- Explicitly abandoned at or before the logical deadline. -/
  | abandoned
  /-- Handle lost without cleanup. -/
  | lost
  deriving DecidableEq, Repr

/-- Why a locally determined error occurred, preserved through observation. -/
inductive LocalFailure where
  /-- A zero duration is not a valid RPC request TTL. -/
  | zeroTtl
  /-- Negative duration or rounded duration outside UInt32. -/
  | ttlRange
  /-- Invalid method. -/
  | method
  /-- Source or priority validation. -/
  | attributes
  /-- Missing or mismatched protected call configuration. -/
  | wireSetup
  /-- The response plan's receiving declaration was refused. The issue names the receiving
  role, the origin, any sending role, the affected senders and the cause. -/
  | receivingRole (issue : UPProtocol.Profile.Wires.Identity.ReceivingIssue)
  /-- Native response profile setup refused, with its typed cause. -/
  | nativeSetup (issue : UPProtocol.Profile.Wires.Native.ProfileSetupIssue)
  /-- The client's completion of an empty sender disagrees with the response route. -/
  | authorityMismatch
  /-- The binding reported zero receivers on this send. -/
  | noServer
  /-- Lost the peer tied to this tenure. -/
  | peerLost
  deriving DecidableEq, Repr

/-- Observed together with the terminal delivery. -/
inductive ObservationReason where
  /-- Error reported at validation or by the binding. -/
  | localFailure (cause : LocalFailure)
  /-- Simultaneous snapshot of the expiry mechanism and its selected diagnostic. -/
  | expiry (cause : ExpiryCause) (diagnostic : TimeoutDiagnostic)
  deriving DecidableEq, Repr

/-- The event alphabet distinguishes confirmed transfer counts from ineligible substitutes. -/
inductive BindingReport where
  /-- Exact receiver count of the identified transfer. -/
  | exact (requestId count : Nat)
  /-- Discovery, listener counts, estimates and other instants. -/
  | estimate (count : Nat)
  /-- Failure of a particular peer incarnation. -/
  | peerFailure (peer : PeerTie)
  /-- A restart report ends the old incarnation and all prior ones for this peer. -/
  | restart (ended : PeerTie)
  deriving DecidableEq, Repr

/-- Identity fixed before submission. The full receiving plan separates protected routes
even if the route keys and method addresses coincide. A plain call has no such plan. -/
structure ResponseRoute where
  /-- Method in the same local address space used for correlation. -/
  method : Uri
  /-- Actual receiving declaration, independent of the request tag or peer tenure. -/
  plan : Option Plan
  deriving DecidableEq, Repr

/-- Profile RPC call slot separating logical deadline completion, observation, timer delivery,
owner charges, lease ownership (`leaseHeld`), peer ties, and typed protected diagnostics. -/
structure ProfileSlot where
  /-- Local generation / tenure. -/
  tenure : Nat
  /-- Last wall-clock sample seen by this slot. -/
  wallNow : Nat
  /-- Validated request (absent only on local validation failure). -/
  request : Option Request := none
  /-- Saved separately so traffic retains the submitted URI, including an empty host. -/
  responseRoute : Option ResponseRoute := none
  /-- Full expected peer pair, when bound. -/
  expectedPeer : Option PeerTie := none
  /-- Binding configuration and the saved tag. -/
  binding : Binding := {}
  /-- Configured local authority for endpoint correlation. -/
  localAuthority : String := ""
  /-- Validation or reported failure. -/
  localFailure : Option LocalFailure := none
  /-- Accompanying reason observed with the terminal result. -/
  observedReason : Option ObservationReason := none
  /-- Ghost trace of advisory outputs to this caller, including optional diagnostics. -/
  advisories : List (RefusalKind × Response) := []
  /-- Request handed off to transport. -/
  sent : Bool := false
  /-- Still-charged owner identities. -/
  owned : List Owner := [.request, .result, .callback]
  /-- Released owner audit log. -/
  released : List Owner := []
  /-- Independent caller lease handle ownership. Observing does NOT clear this. -/
  leaseHeld : Bool := true
  /-- Immutable terminal outcome once decided. -/
  outcome : Option ProfileEnd := none
  /-- Logical completion time: the commit wall time, or `D` for a deadline expiry. -/
  logicalClosedAt : Option Nat := none
  /-- Caller observation of delivered outcome. -/
  observed : Option ProfileDelivery := none
  /-- Wall time of observation (`none` when observed while the wall clock was unreadable). -/
  observedAt : Option Nat := none
  /-- Whether an asynchronous timer wakeup was delivered. -/
  timerDelivered : Bool := false
  /-- Last verified result-3 advisory kind ONLY. -/
  lastAdvisory : Option Nat := none
  /-- Last ordinary admission, payload or unprotected refusal (unchanged on peer mismatch). -/
  lastOrdinary : Option OrdinaryRefusal := none
  /-- Count of unprotected responses on this protected call. -/
  unprotectedCount : Nat := 0
  /-- Refusal diagnostic recorded on expiry. -/
  timeoutDiag : Option TimeoutDiagnostic := none
  /-- Expiry cause recorded on expiry, separately from the refusal diagnostic. -/
  expiryCause : Option ExpiryCause := none

/-- Compute the expiry diagnostic: last verified advisory takes precedence over last ordinary
refusal; unprotected responses never enter `lastAdvisory`. -/
def timeoutDiagnostic (s : ProfileSlot) : TimeoutDiagnostic :=
  match s.lastAdvisory with
  | some k => .verifiedAdvisory k
  | none =>
    match s.lastOrdinary with
    | some o => .ordinaryRefusal o
    | none => .deadline

/-- Logical wall-clock deadline `D = r.start + r.ttl` (`req~ssr-rpc-ttl-wall-clock~1`,
`req~ssr-peer-rpc-ends~1`). -/
def callDeadline (r : Request) : Nat := r.start + r.ttl

/-- Only empty derivation inputs require a local context. The wire validates both sides of
each relation. The invocation must use that receiver context for its own completion too
(req~wire-e2e-data-id-setup-authority-context-checked~2). -/
def clientAuthorityAgrees (name : String) (plan : Plan) : Bool :=
  let role : Configured := if name.isEmpty then .unconfigured else .name name
  (emptyAuthoritySenders plan).isEmpty ||
    (authorityAgreement role plan.key.locality).toOption == some true

/-- The bound declaration disagrees with this invocation's response tuple: another method,
message kind, route resource, or a fixed sink on a response route. -/
def tupleMismatch (r : Request) (p : Protection) : Bool :=
  p.method != r.method || p.plan.key.kind != .response ||
    p.plan.key.resource != r.method.resource.toNat || p.plan.key.sink.isSome

/-- Named refusal of an internally valid receiving declaration bound to another tuple. It
names the receiving role, the receiver origin, the first declared sender and every affected
declared sender in declaration order (`req~ssr-e2e-receiving-role-refusal-role-named~1`,
`req~ssr-e2e-receiving-role-refusal-sender-named~2`). -/
def tupleIssue (p : Protection) : UPProtocol.Profile.Wires.Identity.ReceivingIssue :=
  ⟨p.plan.key, p.role, none, p.plan.senders.head?.map (·.sender), .routeMismatch, .receiver,
    p.plan.senders.map (·.sender)⟩

/-- Check the binding in setup order. The response plan is validated first under its bound
receiving role, and every validation refusal keeps the role-preserving diagnostic of
`validateReceiving`. An internally valid plan bound to another method, kind, resource or fixed
sink is then refused with the named `tupleIssue`
(`req~ssr-e2e-receiving-role-refusal-role-named~1`,
`req~ssr-e2e-receiving-role-refusal-sender-named~2`,
`req~ssr-e2e-receiving-contexts-refusal-named~1`). A native composition then runs its full
profile setup on the exact context, agreement and header, keeping the typed cause. Only after
that can a request leave. Preserve the declared sender inputs. -/
def setupResponseRoute (name : String) (r : Request) (binding : Binding) :
    Except LocalFailure ResponseRoute := do
  let method := resolveLocal name r.method
  if !r.protectedRoute then return ⟨method, none⟩
  let some p := binding.protection | throw .wireSetup
  match UPProtocol.Profile.Wires.Identity.validateReceiving ⟨p.role, p.plan⟩ with
  | .error issue => throw (.receivingRole issue)
  | .ok _ => pure ()
  if tupleMismatch r p then throw (.receivingRole (tupleIssue p))
  if let some issue := p.wire.setupIssue then throw (.nativeSetup issue)
  if !p.wire.responseReady || p.tag.client ≥ 2^32 || p.tag.sent.counter ≥ 2^48 ||
      p.tag.sent.incarnation ≥ 2^80 then throw .wireSetup
  if !clientAuthorityAgrees name p.plan then throw .authorityMismatch
  return ⟨method, some p.plan⟩

/-- Record the immutable binding and full optional peer before any submission. -/
def beginProfileCall (tenure id wallNow : Nat) (i : Invocation)
    (expectedPeer : Option PeerTie := none) (binding : Binding := {}) : ProfileSlot :=
  let initial : ProfileSlot :=
    { tenure, wallNow, expectedPeer, binding, localAuthority := i.localAuthority }
  let fail (code : UCode) (why : LocalFailure) :=
    { initial with
      outcome := some (.delivered (ProfileDelivery.ofUCode code))
      localFailure := some why, logicalClosedAt := some wallNow }
  match prepare id wallNow i with
  | .error code =>
    fail code (if i.micros == 0 then .zeroTtl
      else if i.micros < 0 || i.micros > 4294967295000 then .ttlRange
      else if !i.method.method then .method else .attributes)
  | .ok r =>
    match setupResponseRoute i.localAuthority r binding with
    | .error why => fail .invalidArgument why
    | .ok route => { initial with request := some r, responseRoute := some route }

/-- First qualifying terminal event wins. Only an outstanding transfer can report absence. -/
def applyReport (s : ProfileSlot) (w : Option Nat) (report : BindingReport) : ProfileSlot :=
  let failure := match report with
    | .exact id 0 =>
      if s.sent && s.binding.exactReceivers && s.request.any (·.id == id) then
        some LocalFailure.noServer
      else none
    | .peerFailure peer => if s.expectedPeer == some peer then some LocalFailure.peerLost else none
    | .restart ended =>
      if s.expectedPeer.any (fun p => p.identity == ended.identity &&
          p.incarnation ≤ ended.incarnation) then some LocalFailure.peerLost else none
    | _ => none
  match failure with
  | none => s
  | some why =>
    if s.request.isNone || s.outcome.isSome then s
    else { s with
      outcome := some (.delivered (ProfileDelivery.ofUCode .unavailable))
      localFailure := some why, logicalClosedAt := w }

/-- Strict logical expiry: close a still-pending slot only when `D < wall`
(`req~ssr-rpc-ttl-end-names-cause~2`, `req~ssr-deadline-late-refused~1`). At `wall = D` the call
stays pending, so a completion committed at `D` remains timely. -/
def closeSlotIfDue (s : ProfileSlot) (wall : Nat) : ProfileSlot :=
  match s.outcome, s.request with
  | none, some r =>
    if callDeadline r < wall then
      { s with
        wallNow := wall
        outcome := some (.delivered (ProfileDelivery.ofUCode .deadlineExceeded))
        logicalClosedAt := some (callDeadline r)
        timeoutDiag := some (timeoutDiagnostic s)
        expiryCause := some .deadlinePassed }
    else { s with wallNow := wall }
  | _, _ => { s with wallNow := wall }

/-- Expire a still-pending slot due to a failed required wall-clock read
(`req~ssr-clock-failure-expired~1`). The refusal diagnostic is the same `timeoutDiagnostic` as on
ordinary expiry; the clock failure is recorded only in `expiryCause`. Returns
`(updatedSlot, expiredNow)` where `expiredNow = true` iff this call transitioned from pending to
expired (already-committed outcomes are kept untouched and not recounted). -/
def expireSlotOnClockFailure (s : ProfileSlot) : ProfileSlot × Bool :=
  match s.outcome, s.request with
  | none, some _ =>
    ({ s with
        outcome := some (.delivered (ProfileDelivery.ofUCode .deadlineExceeded))
        timeoutDiag := some (timeoutDiagnostic s)
        expiryCause := some .clockReadFailed }, true)
  | _, _ => (s, false)

/-- Result of the complete tenure tie: slot presence, matching tenure, open call, sent request,
correlation, peer identity tie, and peer incarnation tie. -/
inductive TieResult where
  /-- Tie succeeded for active sent request `r`. -/
  | tied (r : Request)
  /-- Response arrived after completion or for an old/reused tenure. -/
  | late
  /-- Response arrived before the request was handed off. -/
  | preSend
  /-- Response did not match request correlation. -/
  | unrelated
  /-- Correlated request matched slot, but peer identity or incarnation failed tie. -/
  | peerMismatch
  deriving DecidableEq, Repr

/-- The raw and completed sources must agree up to the configured local authority.
No authority completion can alter the service, instance, version or method. -/
def sourcesMatch (s : ProfileSlot) (r : Request) (ev : ArrivalEvidence) : Bool :=
  let view := resolveLocal s.localAuthority
  (ev.rawSource == ev.response.source || view ev.rawSource == ev.response.source) &&
    correlated { r with method := view r.method, source := view r.source }
      { ev.response with source := view ev.response.source, sink := view ev.response.sink }

/-- Actual wire bookkeeping for this serialized claim. No concurrent owner can be
present at the execution entry. This projection never posts a debit. -/
def wireClient (s : ProfileSlot) (r : Request) (cfg : Protection) :
    UPProtocol.Wires.Rpc.Client :=
  { tenure := ⟨r.method.resource.toNat, r.id, s.tenure⟩, plan := cfg.plan
    clientID := cfg.tag.client, sent := cfg.tag.sent, deadline := callDeadline r
    openCall := s.outcome.isNone, advisory := s.lastAdvisory }

/-- Wire observation comes from this copy, with the full peer pair checked atomically. -/
def responseTie (s : ProfileSlot) (gen : Nat) (ev : ArrivalEvidence) :
    UPProtocol.Profile.Wires.Rpc.ResponseTie :=
  ⟨⟨ev.response.source.resource.toNat, ev.response.reqid, gen⟩, s.sent,
    s.expectedPeer.all (fun p => ev.peer == some p)⟩

/-- Require a checked wire claim on protected routes. Earlier execution tests preserve
the distinct late, pre-send, unrelated and peer mismatch branches for both route types. -/
def claimedFor (s : ProfileSlot) (r : Request) (gen : Nat) (ev : ArrivalEvidence) : Bool :=
  s.responseRoute.isSome && (!r.protectedRoute || s.binding.protection.any fun cfg =>
    cfg.method == r.method &&
    (UPProtocol.Profile.Wires.Rpc.decideTenure (wireClient s r cfg)
      (responseTie s gen ev)).toOption.isSome)

/-- Check both peer components as one atom, then access the declaration of this method. -/
def checkTenureTie (slot : Option ProfileSlot) (generation : Nat) (ev : ArrivalEvidence) :
    TieResult :=
  match slot with
  | none => .unrelated
  | some s =>
    if s.tenure != generation || s.outcome.isSome then .late
    else if !s.sent then .preSend
    else match s.request with
      | none => .unrelated
      | some r =>
        if !sourcesMatch s r ev then .unrelated
        else if s.expectedPeer.any (fun p => ev.peer != some p) then .peerMismatch
        else if claimedFor s r generation ev then .tied r else .unrelated

/-- Applicability is a property of this raw source, before local completion. -/
def membershipApplies (_s : ProfileSlot) (r : Request) (ev : ArrivalEvidence) : Bool :=
  r.protectedRoute && ev.rawSource.host == ""

/-- Setup validated each relation with its own locality. Only the exact raw sender on
the tied method is consulted here, before age or numerical binding. -/
def peerMember (s : ProfileSlot) (r : Request) (ev : ArrivalEvidence) : Bool :=
  s.binding.protection.any fun cfg =>
    cfg.method == r.method && cfg.plan.key.kind == .response &&
      cfg.plan.key.resource == r.method.resource.toNat &&
      cfg.plan.key.sink.isNone && member cfg.plan (rawFields ev.rawSource)

/-- Membership runs before age. Zero TTL does not need an age read. -/
def checkArrivalAdmission (s : ProfileSlot) (r : Request) (ev : ArrivalEvidence)
    (wallNow : Option Nat) : Option AdmissionFailure :=
  if membershipApplies s r ev && !peerMember s r ev then some .membership
  else if ev.response.ttl == 0 then none
  else match ev.ageWall wallNow with
    | none => some .wallClockInvalid
    | some w =>
      if w > ev.responseCreatedAt + ev.response.ttl then some .wireExpired else none

/-- Unified client-arrival refusal cause for exact route-ledger accounting. -/
inductive ClientRefusalCause where
  /-- First failure at the encoding check. -/
  | encoding
  /-- First refusal due to native shape. -/
  | nativeShape
  /-- First refusal due to native writer agreement. -/
  | nativeAgreement
  /-- First refusal due to identity mismatch. -/
  | identityMismatch
  /-- First refusal due to undeclared Data-ID. -/
  | undeclaredId
  /-- Invalid serialized inner input. -/
  | invalidInput
  /-- Declared serialized reader allocation failed. -/
  | allocationFailed
  /-- Shared bucket for the three precise request echo diagnostics. -/
  | echoMismatch
  /-- First refusal due to status mismatch. -/
  | statusMismatch
  /-- Late arrival for completed/old tenure. -/
  | late
  /-- Pre-send arrival. -/
  | preSend
  /-- Unrelated request correlation. -/
  | unrelated
  /-- Failed peer identity or incarnation tie (recorded outside call slot). -/
  | peerTieMismatch
  /-- Failed applicable raw declared-sender membership. -/
  | undeclaredSource
  /-- Positive-TTL response expired under wall clock. -/
  | wireExpired
  /-- Wall clock unreadable for positive-TTL response. -/
  | wallClockInvalid
  /-- Wire corruption, plain-route wire refusal, or inconsistent/out-of-range verdict. -/
  | wireCorrupt
  /-- Absent OK payload disallowed by operation contract. -/
  | missingPayload
  /-- Unprotected response on protected route. -/
  | unprotected
  deriving DecidableEq, Repr

/-- Only the membership and age gate produces these causes. -/
def AdmissionFailure.toCause : AdmissionFailure → ClientRefusalCause
  | .membership => .undeclaredSource
  | .wireExpired => .wireExpired
  | .wallClockInvalid => .wallClockInvalid

/-- Unchecked Value is a native shape debit, distinguishable in the ordinary diagnostic. -/
def PayloadFailure.toCause : PayloadFailure → ClientRefusalCause
  | .missingPayload => .missingPayload
  | .encoding => .encoding
  | .native .agreement => .nativeAgreement
  | .native _ => .nativeShape
  | .wireCorrupt => .wireCorrupt
  | .identityMismatch => .identityMismatch
  | .undeclaredId => .undeclaredId
  | .misaddressed | .stale | .wrongCall => .echoMismatch
  | .invalidInput => .invalidInput
  | .allocationFailed => .allocationFailed
  | .statusMismatch => .statusMismatch

/-- Post-admission decision for this request's immutable route. -/
def responseCheck (s : ProfileSlot) (r : Request) (ev : ArrivalEvidence)
    (wall : Option Nat) : ResponseVerdict :=
  if r.protectedRoute then
    match s.binding.protection with
    | none => .refused .wireCorrupt
    | some cfg => checkProtected cfg r ev wall
  else checkPlain s.binding r ev wall

/-- Terminal payload and diagnostic projection on the checked response. -/
def deliveryOf (a : Response) (finalKind : Option Nat := none) : ProfileDelivery :=
  let d := consume a
  ⟨d.code, d.bytes, d.details, d.mismatchedDetails, finalKind⟩

/-- Apply only a tied copy. A refusal alone does not commit a result.
Each advisory is an immediate caller output, independent of terminal observation. -/
def applyTiedResponse (s : ProfileSlot) (r : Request) (ev : ArrivalEvidence)
    (wallNow : Option Nat) : ProfileSlot × Option ClientRefusalCause :=
  match checkArrivalAdmission s r ev wallNow with
  | some pre => ({ s with lastOrdinary := some (.preWire pre) }, some pre.toCause)
  | none =>
    match responseCheck s r ev wallNow with
    | .refused why => ({ s with lastOrdinary := some (.payload why) }, some why.toCause)
    | .unprotected =>
      ({ s with
          unprotectedCount := s.unprotectedCount + 1
          lastOrdinary := some (.unprotected (ev.response.code.getD 0)) }, some .unprotected)
    | .advisory kind =>
      ({ s with
          lastAdvisory := some kind.toNat
          advisories := s.advisories ++ [(kind, ev.response)] }, none)
    | .final kind =>
      ({ s with
          outcome := some (.delivered (deliveryOf ev.response (some kind.toNat)))
          logicalClosedAt := wallNow }, none)
    | .terminal =>
      ({ s with
          outcome := some (.delivered (deliveryOf ev.response))
          logicalClosedAt := wallNow }, none)

/-- Release a pending peer failure at the end of this serialized claim.
An accepted terminal result, or any prior winner, cannot be overwritten. -/
def settleClaim (s : ProfileSlot) (ev : ArrivalEvidence) (wall : Option Nat) : ProfileSlot :=
  match ev.lostDuringCheck with
  | none => s
  | some peer => applyReport s wall (.peerFailure peer)

/-! ## Owner release and leases -/

/-- Owners still in use by the slot's current state. While the call is pending every owner is in
use (the request may still be in transport; result and callback storage await a response). After
delivery, result and callback storage stay in use while a live lease has not observed the result.
Release eligibility is thus indexed by use state, not only by caller-supplied readiness
(`req~ssr-peer-rpc-slot-not-returned-early~1`, `req~ssr-peer-rpc-release-storage-charged~1`). -/
def ownerInUse (s : ProfileSlot) : Owner → Bool
  | .request => s.outcome.isNone
  | .result =>
    s.outcome.isNone ||
      (s.outcome.any (fun e => match e with | .delivered _ => true | _ => false) &&
        s.leaseHeld && s.observed.isNone)
  | .callback =>
    s.outcome.isNone ||
      (s.outcome.any (fun e => match e with | .delivered _ => true | _ => false) &&
        s.leaseHeld && s.observed.isNone)

/-- Restrict a caller-supplied release pass to owners not in use by the slot. -/
def gatedPass (s : ProfileSlot) (p : Pass) : Pass :=
  { p with ready := p.ready.filter (fun o => !ownerInUse s o) }

/-- Release eligible owners from the slot (gated by `ownerInUse`). Does NOT clear `leaseHeld`. -/
def releaseOwners (s : ProfileSlot) (p : Pass) : ProfileSlot :=
  let q := gatedPass s p
  { s with owned := clean s.owned q, released := s.released ++ s.owned.filter q.canFree }

/-- Slot reuse requires terminal outcome, zero remaining owner charges and
lease consumption by drop or abandon (`leaseHeld = false`, `req~ssr-peer-rpc-slot-returned~1`). -/
def slotAvailable (s : ProfileSlot) : Bool :=
  s.outcome.isSome && s.owned.isEmpty && !s.leaseHeld

/-- Caller and lifecycle actions on a profile slot. Response arrivals are NOT a slot action:
they enter ONLY through `ProfileEvent.deliver` -> `deliverIngress`. -/
inductive ProfileAction where
  /-- Submit request to transport. -/
  | submit (code : UCode)
  /-- Tenure-scoped report from the binding. -/
  | report (event : BindingReport)
  /-- Asynchronous timer wakeup. It never expires a call at `wall = D`; expiry is strict. -/
  | closeDeadline
  /-- Abandon consumes the lease. A delivered winner is preserved. -/
  | abandon (pass : Pass)
  /-- Caller observes delivered result (does NOT drop lease). -/
  | observe
  /-- Drop the lease. On a still-pending call this is its cancellation and ends the tenure.
  Reuse also requires a terminal outcome and released owners. -/
  | dropLease
  /-- Deferred owner cleanup pass (does NOT drop lease). -/
  | cleanup (pass : Pass)
  deriving DecidableEq, Repr

/-- Caller action on a slot with a delivered outcome; no action needs a fresh wall value. -/
def driveDelivered (s1 : ProfileSlot) (d : ProfileDelivery) (wall : Option Nat)
    (a : ProfileAction) : ProfileSlot :=
  match a with
  | .observe =>
    if !s1.leaseHeld then s1
    else
      let reason := match s1.expiryCause, s1.timeoutDiag with
        | some cause, some diag => some (ObservationReason.expiry cause diag)
        | _, _ => s1.localFailure.map ObservationReason.localFailure
      { s1 with observed := some d, observedAt := wall, observedReason := reason }
  | .dropLease => { s1 with leaseHeld := false }
  | .abandon pass => releaseOwners { s1 with leaseHeld := false } pass
  | .cleanup pass => releaseOwners s1 pass
  | .closeDeadline => { s1 with timerDelivered := true }
  | .submit _ | .report _ => s1

/-- Caller action on an abandoned slot. -/
def driveAbandoned (s1 : ProfileSlot) (a : ProfileAction) : ProfileSlot :=
  match a with
  | .dropLease => { s1 with leaseHeld := false }
  | .cleanup pass => releaseOwners s1 pass
  | .observe | .abandon _ | .closeDeadline | .submit _ | .report _ => s1

/-- Caller action on a still-pending call (submit, abandon and a lease drop need a readable
wall value). Dropping the lease of a call that is still pending is its cancellation: it ends the
tenure in the same step, exactly as `abandon` with an empty release pass, so the lease is never
detached from an open call and no later response can complete it
(`req~ssr-peer-rpc-tenure-ended-cancellation~1`,
`req~sdk-owned-frame-async-kept-stale-completion~1`). -/
def drivePending (s1 : ProfileSlot) (wall : Option Nat) (a : ProfileAction) : ProfileSlot :=
  match a with
  | .report event => applyReport s1 wall event
  | .submit code =>
    match wall with
    | some w =>
      if s1.sent then s1
      else if code = .ok then { s1 with sent := true }
      else { s1 with
        outcome := some (.delivered (ProfileDelivery.ofUCode code))
        logicalClosedAt := some w }
    | none => s1
  | .closeDeadline => { s1 with timerDelivered := true }
  | .abandon pass =>
    match wall with
    | some w =>
      releaseOwners { s1 with
        outcome := some .abandoned
        logicalClosedAt := some w
        leaseHeld := false } pass
    | none => s1
  | .dropLease =>
    match wall with
    | some w =>
      { s1 with outcome := some .abandoned, logicalClosedAt := some w, leaseHeld := false }
    | none => s1
  | .cleanup pass => releaseOwners s1 pass
  | .observe => s1

/-- Apply a caller/lifecycle action to a slot whose due expiry has already been applied.
`wall` is the step's wall sample when readable. Actions on a committed outcome (observe, lease
drop, cleanup, timer delivery) never need a fresh wall value; time-dependent actions on a pending
call (submit, abandon, lease drop) need one. -/
def driveSettled (s1 : ProfileSlot) (wall : Option Nat) (a : ProfileAction) : ProfileSlot :=
  match s1.outcome with
  | some (.delivered d) => driveDelivered s1 d wall a
  | some .abandoned => driveAbandoned s1 a
  | some .lost => s1
  | none =>
    match s1.request with
    | some _ => drivePending s1 wall a
    | none => s1

/-- Drive a single profile slot at readable wall time `wall`. Strictly past `D` (`D < wall`) the
slot expires at `D` FIRST, before any later action (`abandon` at `D + 1`, etc.) can run; at
`wall = D` it stays pending. -/
def driveProfile (s : ProfileSlot) (generation wall : Nat) (a : ProfileAction) : ProfileSlot :=
  if generation != s.tenure then s
  else driveSettled (closeSlotIfDue s wall) (some wall) a

/-- Drive a single profile slot when the required wall-clock read failed: a still-pending call
expires first (`req~ssr-clock-failure-expired~1`), and the action then runs on the committed
outcome without a wall value (`req~ssr-clock-failure-outcome-exposed~1`). -/
def driveProfileUnclocked (s : ProfileSlot) (generation : Nat) (a : ProfileAction) :
    ProfileSlot :=
  if generation != s.tenure then s
  else driveSettled (expireSlotOnClockFailure s).1 none a

/-! ## Ledgers -/

/-- Unified flat exact refusal ledger (ghost totals) outside individual call slots. -/
structure IngressCounters where
  /-- Exact encoding refusals. -/
  encoding : Nat := 0
  /-- Exact native shape refusals. -/
  nativeShape : Nat := 0
  /-- Exact native writer agreement refusals. -/
  nativeAgreement : Nat := 0
  /-- Exact identity mismatch refusals. -/
  identityMismatch : Nat := 0
  /-- Exact undeclared Data-ID refusals. -/
  undeclaredId : Nat := 0
  /-- Invalid inner encoding after successful integrity checks. -/
  invalidInput : Nat := 0
  /-- Unavailable reader storage after successful parsing. -/
  allocationFailed : Nat := 0
  /-- All three request echo mismatches. -/
  echoMismatch : Nat := 0
  /-- Exact status mismatch refusals. -/
  statusMismatch : Nat := 0
  /-- Responses arriving after completion, for an old tenure, or after slot reuse. -/
  lateResponses : Nat := 0
  /-- Responses arriving before the request was sent. -/
  preSendResponses : Nat := 0
  /-- Responses matching no live slot or failing request correlation. -/
  unrelatedResponses : Nat := 0
  /-- Responses failing peer identity or peer incarnation tie (outside slot). -/
  peerTieMismatch : Nat := 0
  /-- Tied responses refused by applicable declared-sender membership check. -/
  undeclaredSource : Nat := 0
  /-- Tied positive-TTL responses refused as expired under wall clock. -/
  wireExpired : Nat := 0
  /-- Tied positive-TTL responses refused on unreadable response-age wall clock. -/
  wallClockInvalid : Nat := 0
  /-- Tied responses refused for wire corruption, plain-route wire refusal, or verdict mismatch. -/
  wireCorrupt : Nat := 0
  /-- Tied plain-route OK responses refused for missing required payload. -/
  missingPayload : Nat := 0
  /-- Tied protected-route responses refused as unprotected. -/
  unprotectedResponses : Nat := 0
  /-- Pending RPC calls ended as expired due to a failed required deadline-clock read. -/
  deadlineClockFailures : Nat := 0
  /-- Protected server requests refused by applicable raw declared-sender membership. -/
  serverUndeclaredSource : Nat := 0
  /-- Server requests refused for zero TTL. -/
  serverZeroTtl : Nat := 0
  /-- Server requests refused for unreadable wall clock. -/
  serverClockInvalid : Nat := 0
  /-- Server requests refused as expired under wall clock. -/
  serverExpired : Nat := 0
  /-- Exact missing payload refusals. -/
  serverMissingPayload : Nat := 0
  /-- Exact encoding refusals. -/
  serverEncoding : Nat := 0
  /-- Exact native shape refusals. -/
  serverNativeShape : Nat := 0
  /-- Exact native writer agreement refusals. -/
  serverNativeAgreement : Nat := 0
  /-- Server E2E wire refusals carrying a named refusal kind (1–7). -/
  serverWireRefusals : Nat := 0
  /-- Plain decoder refusals. -/
  serverPlainDecode : Nat := 0
  /-- Malformed input at the installed protected reader. -/
  serverInvalidInput : Nat := 0
  /-- Storage unavailable at the protected reader's declared allocation site. -/
  serverAllocationFailed : Nat := 0
  /-- Protected-route server requests with no E2E header (own route counter, not E2E counter). -/
  serverUnprotected : Nat := 0
  /-- Server E2E wire refusals as `corrupt`. -/
  serverWireCorrupt : Nat := 0
  /-- Server E2E wire refusals as identity mismatch. -/
  serverWireIdentityMismatch : Nat := 0
  /-- Server E2E wire refusals as non-corrupt undeclared data ID. -/
  serverWireUndeclaredId : Nat := 0
  /-- Permitted refusal answers that could not be sent (own event, not a request count). -/
  serverUnsentAnswers : Nat := 0
  deriving DecidableEq, Repr

/-- Debit exactly one client refusal cause in the flat ledger. -/
def IngressCounters.recordClientRefusal (ic : IngressCounters) :
    ClientRefusalCause → IngressCounters
  | .encoding => { ic with encoding := ic.encoding + 1 }
  | .nativeShape => { ic with nativeShape := ic.nativeShape + 1 }
  | .nativeAgreement => { ic with nativeAgreement := ic.nativeAgreement + 1 }
  | .identityMismatch => { ic with identityMismatch := ic.identityMismatch + 1 }
  | .undeclaredId => { ic with undeclaredId := ic.undeclaredId + 1 }
  | .invalidInput => { ic with invalidInput := ic.invalidInput + 1 }
  | .allocationFailed => { ic with allocationFailed := ic.allocationFailed + 1 }
  | .echoMismatch => { ic with echoMismatch := ic.echoMismatch + 1 }
  | .statusMismatch => { ic with statusMismatch := ic.statusMismatch + 1 }
  | .late => { ic with lateResponses := ic.lateResponses + 1 }
  | .preSend => { ic with preSendResponses := ic.preSendResponses + 1 }
  | .unrelated => { ic with unrelatedResponses := ic.unrelatedResponses + 1 }
  | .peerTieMismatch => { ic with peerTieMismatch := ic.peerTieMismatch + 1 }
  | .undeclaredSource => { ic with undeclaredSource := ic.undeclaredSource + 1 }
  | .wireExpired => { ic with wireExpired := ic.wireExpired + 1 }
  | .wallClockInvalid => { ic with wallClockInvalid := ic.wallClockInvalid + 1 }
  | .wireCorrupt => { ic with wireCorrupt := ic.wireCorrupt + 1 }
  | .missingPayload => { ic with missingPayload := ic.missingPayload + 1 }
  | .unprotected => { ic with unprotectedResponses := ic.unprotectedResponses + 1 }

/-- Read the flat-ledger bucket of a client refusal cause. -/
def ClientRefusalCause.count (ic : IngressCounters) : ClientRefusalCause → Nat
  | .encoding => ic.encoding
  | .nativeShape => ic.nativeShape
  | .nativeAgreement => ic.nativeAgreement
  | .identityMismatch => ic.identityMismatch
  | .undeclaredId => ic.undeclaredId
  | .invalidInput => ic.invalidInput
  | .allocationFailed => ic.allocationFailed
  | .echoMismatch => ic.echoMismatch
  | .statusMismatch => ic.statusMismatch
  | .late => ic.lateResponses
  | .preSend => ic.preSendResponses
  | .unrelated => ic.unrelatedResponses
  | .peerTieMismatch => ic.peerTieMismatch
  | .undeclaredSource => ic.undeclaredSource
  | .wireExpired => ic.wireExpired
  | .wallClockInvalid => ic.wallClockInvalid
  | .wireCorrupt => ic.wireCorrupt
  | .missingPayload => ic.missingPayload
  | .unprotected => ic.unprotectedResponses

/-- Total client response refusals recorded across all causes in the flat ledger. -/
def IngressCounters.totalClientRefusals (ic : IngressCounters) : Nat :=
  ic.encoding + ic.nativeShape + ic.nativeAgreement + ic.identityMismatch +
    ic.undeclaredId + ic.echoMismatch + ic.statusMismatch + ic.invalidInput + ic.allocationFailed +
    ic.lateResponses + ic.preSendResponses + ic.unrelatedResponses + ic.peerTieMismatch +
    ic.undeclaredSource + ic.wireExpired + ic.wallClockInvalid + ic.wireCorrupt +
    ic.missingPayload + ic.unprotectedResponses

/-- Server request refusal cause: the first refusing check of the ordered server checks. -/
inductive ServerRefusalCause where
  /-- Prerequisite P3: applicable raw declared-sender membership failed. Silent, before TTL. -/
  | undeclaredSource
  /-- Check 1: zero TTL. -/
  | zeroTtl
  /-- Check 1: wall clock cannot be read. -/
  | clockInvalid
  /-- Check 1: positive-TTL request expired. -/
  | expired
  /-- Check 2 (E2E route): no E2E header (absent payload or non-E2E encoding). -/
  | unprotected
  /-- First refusal due to missing payload. -/
  | missingPayload
  /-- First failure at the encoding check. -/
  | encoding
  /-- First refusal due to native shape. -/
  | nativeShape
  /-- First refusal due to native writer agreement. -/
  | nativeAgreement
  /-- Check 3: E2E wire finds the request corrupt. -/
  | wireCorrupt
  /-- Check 3: E2E wire identity mismatch. -/
  | wireIdentityMismatch
  /-- Check 3: non-corrupt undeclared data ID. -/
  | wireUndeclaredId
  /-- Check 3: E2E wire refusal with a named kind. -/
  | wireKind (kind : RefusalKind)
  /-- Check 4: plain decoder refusal. -/
  | decode
  /-- The protected format rejects these bytes for this type. -/
  | invalidInput
  /-- A declared protected reader allocation failed on valid input. -/
  | allocationFailed
  deriving DecidableEq, Repr

/-- Debit exactly one server refusal cause in the flat ledger. -/
def IngressCounters.recordServerRefusal (ic : IngressCounters) :
    ServerRefusalCause → IngressCounters
  | .undeclaredSource => { ic with serverUndeclaredSource := ic.serverUndeclaredSource + 1 }
  | .zeroTtl => { ic with serverZeroTtl := ic.serverZeroTtl + 1 }
  | .clockInvalid => { ic with serverClockInvalid := ic.serverClockInvalid + 1 }
  | .expired => { ic with serverExpired := ic.serverExpired + 1 }
  | .unprotected => { ic with serverUnprotected := ic.serverUnprotected + 1 }
  | .missingPayload => { ic with serverMissingPayload := ic.serverMissingPayload + 1 }
  | .encoding => { ic with serverEncoding := ic.serverEncoding + 1 }
  | .nativeShape => { ic with serverNativeShape := ic.serverNativeShape + 1 }
  | .nativeAgreement => { ic with serverNativeAgreement := ic.serverNativeAgreement + 1 }
  | .wireCorrupt => { ic with serverWireCorrupt := ic.serverWireCorrupt + 1 }
  | .wireIdentityMismatch =>
    { ic with serverWireIdentityMismatch := ic.serverWireIdentityMismatch + 1 }
  | .wireUndeclaredId => { ic with serverWireUndeclaredId := ic.serverWireUndeclaredId + 1 }
  | .wireKind _ => { ic with serverWireRefusals := ic.serverWireRefusals + 1 }
  | .decode => { ic with serverPlainDecode := ic.serverPlainDecode + 1 }
  | .invalidInput => { ic with serverInvalidInput := ic.serverInvalidInput + 1 }
  | .allocationFailed => { ic with serverAllocationFailed := ic.serverAllocationFailed + 1 }

/-- Aggregate view over disjoint reader counters. No aggregate debit is posted. -/
def IngressCounters.serverDecodeRefusals (ic : IngressCounters) : Nat :=
  ic.serverPlainDecode + ic.serverInvalidInput + ic.serverAllocationFailed

/-- Total server request refusals across all distinct server causes (one count per request;
unsent answers are separate events and are not included). -/
def IngressCounters.totalServerRefusals (ic : IngressCounters) : Nat :=
  ic.serverUndeclaredSource + ic.serverZeroTtl + ic.serverClockInvalid + ic.serverExpired +
    ic.serverUnprotected +
    ic.serverEncoding + ic.serverMissingPayload + ic.serverNativeShape + ic.serverNativeAgreement +
    ic.serverWireCorrupt + ic.serverWireIdentityMismatch +
    ic.serverWireUndeclaredId + ic.serverWireRefusals + ic.serverDecodeRefusals

/-- Route-keyed fault cause. -/
inductive FaultCause where
  /-- Client response refusal. -/
  | client (c : ClientRefusalCause)
  /-- Server request refusal. -/
  | server (c : ServerRefusalCause)
  /-- Pending call ended by a failed required deadline-clock read. -/
  | deadlineClockFailure
  deriving DecidableEq, Repr

/-- Fault counter saturation value `2^32 − 1` (`req~ssr-fault-counter-saturates~1`). -/
def faultCeiling : Nat := 2 ^ 32 - 1

/-- Saturating projection of an exact ghost total to the observable fault counter. -/
def saturate (n : Nat) : Nat := min n faultCeiling

/-- Increment exactly one `(route, cause)` cell of an exact route-keyed ledger. -/
def bumpFault (f : Uri → FaultCause → Nat) (u : Uri) (c : FaultCause) :
    Uri → FaultCause → Nat :=
  fun u' c' => if u' = u ∧ c' = c then f u' c' + 1 else f u' c'

/-! ## Server requests -/

/-- Server E2E wire verification outcome for a request that passed checks 1 and 2. -/
inductive ServerWireVerdict where
  /-- E2E wire verification succeeded. -/
  | ok
  /-- E2E wire finds the request corrupt (whatever data ID it names). -/
  | corrupt
  /-- Non-corrupt request whose declared data ID differs from the expected one. -/
  | identityMismatch
  /-- Non-corrupt request whose data ID was never declared. -/
  | undeclaredDataId
  /-- Other E2E wire refusal with its wire-assigned class and named kind. -/
  | refused (cls : RefusalClass) (kind : RefusalKind)
  deriving DecidableEq, Repr

/-- Pre-judgment projection of the method's actual sender slot. Replay history and setup
validity are supplied by the wire. There is no input for cause, class or kind. -/
structure ServerWire where
  /-- Route-selected composition. -/
  wire : Composition
  /-- Admitted numerical sender declaration. -/
  numbers : Numbers
  /-- Method replay policy. -/
  policy : Replay.Policy
  /-- Current reference window. -/
  state : Replay.State
  /-- Held claim, if any. -/
  held : Option Stamp
  /-- Incarnation at join. -/
  first : Option Nat
  /-- Strict retired incarnation high. -/
  retiredHigh : Option Nat

/-- Reconstruct the decision-relevant slot without importing any replay counters. -/
def ServerWire.slot (x : ServerWire) : Replay.Slot :=
  { state := x.state, held := x.held, first := x.first, retiredHigh := x.retiredHigh }

/-- Profile classifier on this request's pre-judgment history. -/
def classifyRefusal (x : ServerWire) (tag : Stamp) (why : Replay.Cause) : ServerWireVerdict :=
  match UPProtocol.Profile.Wires.Rpc.profileAnswer x.policy x.slot tag why with
  | .silent => .corrupt
  | .invalidArgument => .undeclaredDataId
  | .control final k =>
    match RefusalKind.ofNat? k with
    | none => .corrupt
    | some kind => .refused (if final then .final else .advisory) kind

/-- Contention precedes history access. Otherwise the stamp is read from the admitted bytes. -/
def judgeRequest (x : ServerWire) (tag : Stamp) : ServerWireVerdict :=
  if x.policy.route != .request || !Replay.eligible x.policy then .corrupt
  else if x.held.isSome then classifyRefusal x tag .contended
  else match (Replay.dispatch x.policy x.state tag).refusal with
    | none => .ok
    | some why => classifyRefusal x tag why

/-- A parsable copy after binding, metadata, peer and applicable sender admission.
Each arrival has its own owner. Projection fields support isolated serverCheck judgments.
Live protected admission rebuilds them from the installed receiver on every arrival and
re-applies that receiver's raw declared-sender membership before any TTL check. -/
structure ServerRequest where
  /-- Request message identity. -/
  id : Nat
  /-- Method address. -/
  method : Uri
  /-- Reply address. -/
  source : Uri
  /-- UUIDv7 creation timestamp. -/
  createdAt : Nat
  /-- Wire TTL. -/
  ttl : Nat
  /-- Original priority. -/
  priority : UPriority := .cs4
  /-- None selects a plain route. -/
  protection : Option ServerWire := none
  /-- Plain decoder from registration. -/
  plain : PlainWire := .serialized 0
  /-- Operation contract on plain routes. -/
  allowAbsent : Bool := false
  /-- Actual payload, distinct from absence even at zero length. -/
  payload : Option Payload := none

/-- Server-side request admission verdict distinguishing every ordered check stage. -/
inductive ServerAdmitVerdict where
  /-- Request passed all ordered checks and was dispatched to handler. -/
  | admitted
  /-- Prerequisite P3: undeclared raw source on a protected route, before any TTL check. -/
  | undeclaredSource
  /-- Check 1: zero-TTL RPC request refused before payload checks. -/
  | zeroTtl
  /-- Check 1: wall clock unreadable/invalid before payload checks. -/
  | invalidClock
  /-- Check 1: request expired under wall clock before payload checks. -/
  | expired
  /-- Check 2 (E2E route): request has no E2E header. -/
  | unprotected
  /-- Check 2: payload admission (non-E2E) or protected-native preflight (E2E) failed. -/
  | preflightFailed
  /-- Check 3: E2E wire refused the request with this wire verdict. -/
  | wireRefused (verdict : ServerWireVerdict)
  /-- Check 4: payload decode failed. -/
  | decodeFailed
  /-- No matching handler, busy handler, or duplicate dispatch. -/
  | unmatched
  deriving DecidableEq, Repr

/-- Reply that the server is permitted to give for a refusal (`rpc-server-refusals-and-sets`). -/
inductive ServerReply where
  /-- No answer: undeclared-source, expired, clock-unreadable, E2E pre-wire, corrupt and
  identity-mismatch refusals (`req~ssr-peer-rpc-expired-not-answered~1`,
  `req~ssr-peer-rpc-pre-e2e-not-answered~1`,
  `req~ssr-e2e-server-no-answer-corrupt-or-mismatch~1`). -/
  | silent
  /-- `InvalidArgument`: non-E2E zero TTL / payload admission, undeclared data ID, decode. -/
  | invalidArgument
  /-- The wire's refusal answer with its class unchanged (`req~ssr-e2e-class-unchanged~1`). -/
  | wireRefusal (cls : RefusalClass) (kind : RefusalKind)
  deriving DecidableEq, Repr

/-- Full server decision for one request: verdict, the one refusal cause it counts, and the
permitted reply. -/
structure ServerDecision where
  /-- Admission verdict. -/
  verdict : ServerAdmitVerdict
  /-- The one counted cause (`none` iff admitted). -/
  cause : Option ServerRefusalCause
  /-- Permitted reply. -/
  reply : ServerReply
  deriving DecidableEq, Repr

/-- The Boolean is the plain decoder's result. Protected serialized requests use the
installed reader instead. A protected native Value has already passed preflight. -/
def serverDecodeCheck : Payload → ServerDecision
  | .serialized _ _ false => ⟨.decodeFailed, some .decode, .invalidArgument⟩
  | _ => ⟨.admitted, none, .silent⟩

/-- Only successful replay can produce a readback. Both reader refusals require the same
answer, with distinct accounting (req~ssr-peer-rpc-request-counted-under-cause~1). -/
def serverReadDecision {α : Type} : Except UPProtocol.Wires.Rpc.Failure α → ServerDecision
  | .ok _ => ⟨.admitted, none, .silent⟩
  | .error .invalidInput => ⟨.decodeFailed, some .invalidInput, .invalidArgument⟩
  | .error .allocationFailed => ⟨.decodeFailed, some .allocationFailed, .invalidArgument⟩
  | .error _ => ⟨.wireRefused .corrupt, some .wireCorrupt, .silent⟩

/-- Decode the same retained image as the checked receive after its successful wire judgment,
through the shared checked body: an image beyond the inner input bound is refused as
`.invalidInput` before the decoder runs (`req~wire-serialized-invalid-input-refused~1`).
Protected native needs no second check (req~ssr-peer-rpc-decode-no-own-native-check~1). -/
def protectedDecode : Composition → Payload → ServerDecision
  | .serialized d, .serialized _ bs available =>
    serverReadDecision (Serialized.decodeChecked d bs available)
  | .native .., .native .. => ⟨.admitted, none, .silent⟩
  | _, _ => ⟨.preflightFailed, some .encoding, .silent⟩

/-- Corruption precedes numerical identity. The same image supplies its stamp to replay. -/
def requestWire (x : ServerWire) (p : Payload) : ServerWireVerdict :=
  let bs := p.bytes
  let covered := match x.wire with
    | .serialized .. => bs.drop 48
    | .native a .. => Native.meaningful a 48 bs
  if !integrity .request bs covered true then .corrupt
  else match classifyID x.numbers (field bs 0 4) with
    | some .corrupt => .corrupt
    | some .identityMismatch => .identityMismatch
    | some .undeclaredID => .undeclaredDataId
    | none => judgeRequest x (stamp bs)

/-- Exact preservation of the classifier's class and kind through admission. -/
def serverWireCheck (x : ServerWire) (p : Payload) : ServerDecision :=
  match requestWire x p with
  | .corrupt => ⟨.wireRefused .corrupt, some .wireCorrupt, .silent⟩
  | .identityMismatch => ⟨.wireRefused .identityMismatch, some .wireIdentityMismatch, .silent⟩
  | .undeclaredDataId =>
    ⟨.wireRefused .undeclaredDataId, some .wireUndeclaredId, .invalidArgument⟩
  | .refused cls k =>
    ⟨.wireRefused (.refused cls k), some (.wireKind k), .wireRefusal cls k⟩
  | .ok => protectedDecode x.wire p

/-- Protected preflight checks the very image subsequently verified by the wire. -/
def serverPreflight (x : ServerWire) (src : Uri) (p : Payload) : Option ServerRefusalCause :=
  match x.wire, p with
  | .native a ctx ok, .native f checks =>
    if f.packet.sender != rawFields src then some .nativeShape
    else match nativePreflight ctx a f ok false with
      | .error .agreement => some .nativeAgreement
      | .error _ => some .nativeShape
      | .ok _ => if checks.complete then none else some .nativeShape
  | .native .., _ => some .nativeShape
  | .serialized .., .native .. => some .encoding
  | .serialized d, .serialized _ bs _ =>
    if !Serialized.setup d || d.kind != .request || bs.length > d.outerCeiling then
      some .encoding
    else none

/-- Route-fixed part of the protected preflight. It reads the installed composition and the
retained image only, never a bound sender, so it also judges a declared sender whose source
binds no numbers. `serverPreflight` is this same check on a snapshot's composition. -/
def Composition.preflight (wire : Composition) (src : Uri) (p : Payload) :
    Option ServerRefusalCause :=
  match wire, p with
  | .native a ctx ok, .native f checks =>
    if f.packet.sender != rawFields src then some .nativeShape
    else match nativePreflight ctx a f ok false with
      | .error .agreement => some .nativeAgreement
      | .error _ => some .nativeShape
      | .ok _ => if checks.complete then none else some .nativeShape
  | .native .., _ => some .nativeShape
  | .serialized .., .native .. => some .encoding
  | .serialized d, .serialized _ bs _ =>
    if !Serialized.setup d || d.kind != .request || bs.length > d.outerCeiling then
      some .encoding
    else none

/-- Integrity of a retained request image under the installed composition, judged before any
numerical identity is consulted (`req~wire-e2e-corrupt-first~1`). `requestWire` begins with this
same test. -/
def Composition.intact (wire : Composition) (p : Payload) : Bool :=
  let bs := p.bytes
  let covered := match wire with
    | .serialized .. => bs.drop 48
    | .native a .. => Native.meaningful a 48 bs
  integrity .request bs covered true

/-- The plain route performs its native layout check during decode. An unestablished
writer keeps the agreement cause even if the supplied evidence is also incomplete. -/
def serverPlainDecode (wire : PlainWire) (src : Uri) (p : Payload) : ServerDecision :=
  match wire, p with
  | .serialized _, .serialized .. => serverDecodeCheck p
  | .native a ctx, .native f checks =>
    match plainNative ctx a src f checks with
    | some .agreement => ⟨.decodeFailed, some .nativeAgreement, .invalidArgument⟩
    | some _ => ⟨.decodeFailed, some .nativeShape, .invalidArgument⟩
    | none => ⟨.admitted, none, .silent⟩
  | _, _ => ⟨.decodeFailed, some .encoding, .invalidArgument⟩

/-- Payload admission, then E2E, then decode. An absent plain payload invokes no decoder. -/
def serverPayloadCheck (req : ServerRequest) : ServerDecision :=
  match req.protection with
  | none =>
    match req.payload.filter Payload.present with
    | none =>
      if req.allowAbsent then ⟨.admitted, none, .silent⟩
      else ⟨.preflightFailed, some .missingPayload, .invalidArgument⟩
    | some p =>
      if p.encoding != req.plain.encoding then
        ⟨.preflightFailed, some .encoding, .invalidArgument⟩
      else serverPlainDecode req.plain req.source p
  | some x =>
    match req.payload.filter Payload.present with
    | none => ⟨.unprotected, some .unprotected, .silent⟩
    | some p =>
      if p.encoding != x.wire.encoding then ⟨.unprotected, some .unprotected, .silent⟩
      else match serverPreflight x req.source p with
        | some c => ⟨.preflightFailed, some c, .silent⟩
        | none => serverWireCheck x p

/-- Ordered checks for every matched request, before consulting handler capacity
(`req~ssr-peer-rpc-check-order~2`). -/
def serverCheck (wallNow : Option Nat) (req : ServerRequest) : ServerDecision :=
  if req.ttl == 0 then
    ⟨.zeroTtl, some .zeroTtl, if req.protection.isSome then .silent else .invalidArgument⟩
  else match wallNow with
    | none => ⟨.invalidClock, some .clockInvalid, .silent⟩
    | some w =>
      if w > req.createdAt + req.ttl then ⟨.expired, some .expired, .silent⟩
      else serverPayloadCheck req

/-- Local refusal status recorded for a server refusal verdict. -/
def ServerAdmitVerdict.localCode : ServerAdmitVerdict → UCode
  | .zeroTtl | .preflightFailed | .decodeFailed => .invalidArgument
  | .undeclaredSource => .permissionDenied
  | .invalidClock => .unavailable
  | .expired => .deadlineExceeded
  | .unprotected => .unauthenticated
  | .wireRefused .corrupt => .dataLoss
  | .wireRefused .identityMismatch => .failedPrecondition
  | .wireRefused .undeclaredDataId => .invalidArgument
  | .wireRefused (.refused _ _) => .aborted
  | .wireRefused .ok | .admitted | .unmatched => .failedPrecondition

/-- One fixed reply record. No request bytes, decoder state or frame owner are retained. -/
structure ReplyState where
  /-- Correlation ID. -/
  reqId : Nat
  /-- Method identity. -/
  method : Uri
  /-- Reply address. -/
  destination : Uri
  /-- Copied priority. -/
  priority : UPriority
  /-- Copied TTL. -/
  ttl : Nat
  /-- Wire tag when read. -/
  tag : Option RequestTag
  deriving DecidableEq, Repr

/-- Save a tag only after reaching the wire. Silent decisions need no reply record. -/
def saveReply (req : ServerRequest) : ReplyState :=
  let tag := req.protection.bind fun _ => req.payload.map fun p =>
    RequestTag.mk (field p.bytes 0 4) (stamp p.bytes)
  ⟨req.id, req.method, req.source, req.priority, req.ttl, tag⟩

section CheckedResponder
open UPProtocol.Profile.Wires.Sender (BoundResponder RequestInput ReplyRow checkRequest)
open UPProtocol.Profile.Wires.Rpc (RustTable)

/-- Construct the protected observation from the installed wire and the retained image.
The serialized Boolean conveys storage availability only. This execution-level responder holds
no native copy custody of its own, so a native observation carries an empty live-destination
ledger; the copy-custody ledger is enforced where it exists, by `Sender.screenRequest` on a
request that carries it and by `Native.receiveCopyChecked`. -/
def Composition.input (src : Uri) : Composition → Payload → Option RequestInput
  | .serialized d, .serialized enc bs available =>
    some (.serialized d ⟨rawFields src,bs,true,true⟩ enc true available)
  | .native a ctx _, .native f _ => some (.native ctx a f (fun _ => true) .stable [])
  | _, _ => none

/-- The sole observable decode result at the reply boundary. The checked reader is reached
only on accepted replay, through the checked bounded receive, so input beyond the inner input
bound reads back `.invalidInput` under every decoder. Native and earlier stops produce no
serialized readback. -/
def boundedRead (t : RustTable) : RequestInput → Option ServerDecision
  | .serialized d a enc present available =>
    let j := UPProtocol.Profile.Wires.Serialized.receiveValueBoundedChecked
      d t a enc present available
    j.readback.map serverReadDecision
  | .native .. => none

/-- Match metadata, physical image, allocation contract and type limits. This structural
test alone cannot establish decoder agreement. checkedReplyState checks both receipts. -/
def sameInput (src : RawSource) (wire : Composition) (p : Payload) : RequestInput → Bool
  | .serialized d a enc present readOK =>
    match wire, p with
    | .serialized route, .serialized _ _ available =>
      present && a.onTime && a.formatOK && a.sender == src && a.payload == p.bytes &&
        d.outer == enc && route.outer == enc && p.encoding == enc &&
        d.inner.minimum == route.inner.minimum && d.inner.maximum == route.inner.maximum &&
        d.inner.maxInput == route.inner.maxInput && d.inner.grammarMax == route.inner.grammarMax &&
        d.inner.allocateRead == route.inner.allocateRead &&
        d.described == route.described && d.kind == route.kind && d.maxExtent == route.maxExtent &&
        d.routeBound == route.routeBound && readOK == available
    | _, _ => false
  | .native ctx a f _ _ _ =>
    match wire, p with
    | .native b context _, .native g _ =>
      a == b && ctx == context && f.packet.sender == src && f == g
    | _, _ => false

/-- The sender's mandatory row and the execution decision must coincide. A silent
refusal has no row. Only an admitted request permits a handler-selected result. -/
def matchesRow (d : ServerDecision) : Option ReplyRow → Bool
  | none => d.verdict == .admitted
  | some row =>
    match d.reply with
    | .silent => false
    | .invalidArgument => row.result == 1 && row.status == .invalidArgument && row.refusal == 0
    | .wireRefusal cls kind =>
      row.result == (if cls == .final then 2 else 3) && row.status == .aborted &&
        row.refusal == kind.toNat

/-- Check the projection against the original table, endpoint and screened observation
when connecting the execution model to the protected responder. Apply only to answerable
decisions before return submission. The table and input never enter the saved fields.
This is a pure consistency check, with no second transaction or accounting effect. -/
def checkedReplyState (r : BoundResponder) (t : RustTable) (input : RequestInput)
    (req : ServerRequest) (wall : Option Nat) : Option ReplyState := do
  let x ← req.protection
  let p ← req.payload
  let d := serverCheck wall req
  guard (d.verdict == .admitted || d.reply != .silent)
  let src := rawFields req.source
  guard (r.role.sender == rawFields req.method && sameInput src x.wire p input)
  guard (bindSource t.table.plan src == .bound x.numbers)
  let id := x.numbers.expected
  let cell := t.table.cells id
  guard (x.policy == t.table.policy id && x.state == cell.state && x.held == cell.held &&
    x.first == cell.first && x.retiredHigh == cell.retiredHigh)
  let some installed := x.wire.input req.source p | none
  let some actual := checkRequest r t installed | none
  guard (actual.val == p.bytes && matchesRow d actual.required)
  let some tag := checkRequest r t input | none
  guard (tag.val == p.bytes && matchesRow d tag.required)
  guard (boundedRead t input == boundedRead t installed)
  return saveReply req

/-- A route owns the request decoder. Incoming payloads cannot replace the composition. -/
inductive RequestCodec where
  /-- The deployed serialized request grammar. -/
  | serialized (d : Serialized.Composition UPProtocol.Wires.Bytes)
  /-- The native method's agreed route and address domain. -/
  | native (a : Native.Agreement) (ctx : ProfileContext) (setup : Native.setup a 48 = none)

/-- The checked receiver is installed with the method and persists across handler returns. -/
structure Receiver where
  /-- The method's verified response identity. -/
  responder : BoundResponder
  /-- History up to this exact event. -/
  current : RustTable
  /-- Fixed request composition. -/
  codec : RequestCodec

/-- The live receiver and its snapshot share one installed descriptor. -/
def RequestCodec.composition : RequestCodec → Composition
  | .serialized d => .serialized d
  | .native a ctx h => .native a ctx h

/-- Only setup and checked sender history can supply the projection for a live judgment. -/
def Receiver.snapshot (rx : Receiver) (n : Numbers) : ServerWire :=
  let t := rx.current.table
  let cell := t.cells n.expected
  ⟨rx.codec.composition,n,t.policy n.expected,cell.state,cell.held,cell.first,cell.retiredHigh⟩

/-- Construct the same observation as the checked snapshot. -/
def RequestCodec.input (src : Uri) (codec : RequestCodec) : Payload → Option RequestInput :=
  codec.composition.input src

/-- Commit exactly the screened stamp, including contention and post-commit decode failure.
An undeclared numerical ID never acquired a slot. -/
def Receiver.advance (rx : Receiver) (bs : UPProtocol.Wires.Bytes) : Receiver :=
  let t := rx.current
  let id := field bs 0 4
  let s := stamp bs
  let updated := (Replay.transact t.table id s).table
  { rx with current := RustTable.resume updated (.step id s t.checked) }

/-- A protected request may dispatch only when the checked sender permits a handler row.
For mandatory rows, preserve both class and kind. The invalid-argument row distinguishes
a rejected numerical ID from a committed request whose inner reader failed. -/
def mandated (ns : Numbers) (id : Nat) (t : RustTable) (input : RequestInput) :
    Option ReplyRow → ServerDecision
  | none => ⟨.admitted, none, .silent⟩
  | some row =>
    if row.result == 1 then
      if id ∈ ns.declared then
        (boundedRead t input).getD ⟨.wireRefused .corrupt, some .wireCorrupt, .silent⟩
      else ⟨.wireRefused .undeclaredDataId, some .wireUndeclaredId, .invalidArgument⟩
    else
      let cls := if row.result == 2 then RefusalClass.final else .advisory
      match RefusalKind.ofNat? row.refusal with
      | some k => ⟨.wireRefused (.refused cls k), some (.wireKind k), .wireRefusal cls k⟩
      | none => ⟨.wireRefused .corrupt, some .wireCorrupt, .silent⟩

/-- One decision, the saved answer fields and the receiver for the next event. -/
structure ServerScreen where
  /-- Single ordered disposition. -/
  decision : ServerDecision
  /-- Fields available for dispatch or the one permitted answer. -/
  saved : ReplyState
  /-- Checked history after this event. -/
  next : Option Receiver

/-- No wire tag is available before the wire or on a silent failure. -/
def earlyScreen (req : ServerRequest) (rx : Option Receiver) (d : ServerDecision) :
    ServerScreen :=
  ⟨d,⟨req.id,req.method,req.source,req.priority,req.ttl,none⟩,rx⟩

/-- Authorization for the one emission comes from the current table's mandatory row.
A tagless observation cannot authorize dispatch or an answer. A retained input is built
locally, so no incoming policy, cell, class, stamp or previous check can select the result. -/
def screenWire (rx : Receiver) (req : ServerRequest) (n : Numbers) (p : Payload) :
    ServerScreen := Id.run do
  let fail := earlyScreen req (some rx) ⟨.wireRefused .corrupt, some .wireCorrupt, .silent⟩
  let some input := rx.codec.input req.source p | return fail
  let some tag := checkRequest rx.responder rx.current input
    | let stop := earlyScreen req (some rx)
      let mismatch := stop ⟨.wireRefused .identityMismatch, some .wireIdentityMismatch, .silent⟩
      return match input with
      | .serialized d a enc present available =>
        let del := UPProtocol.Profile.Wires.Serialized.receiveValueBoundedChecked
          d rx.current a enc present available
        match del.receipt.stage with
        | .encoding | .setup => stop ⟨.preflightFailed, some .encoding, .silent⟩
        | .integrity .identityMismatch => mismatch
        | _ => fail
      | .native .. =>
        if requestWire (rx.snapshot n) p == .identityMismatch then mismatch else fail
  let id := field tag.val 0 4
  let d := mandated n id rx.current input tag.required
  if tag.val != p.bytes || !matchesRow d tag.required then return fail
  else
    let saved := ReplyState.mk req.id req.method req.source req.priority req.ttl
      (some ⟨id,stamp tag.val⟩)
    return ⟨d,saved,some (if id ∈ n.declared then rx.advance tag.val else rx)⟩

/-- Silent refusal by the installed plan's raw declared-sender membership. -/
def undeclared : ServerDecision := ⟨.undeclaredSource, some .undeclaredSource, .silent⟩

/-- The installed plan's raw declared-sender membership test, on the uncompleted source. It
applies when the source authority or the method's fixed-sink authority is empty, and derives
no numerical ID (`req~ssr-peer-rpc-prerequisites-first~1`). -/
def Receiver.admitsSource (rx : Receiver) (src : Uri) : Bool :=
  member rx.current.table.plan (rawFields src)

/-- Request TTL checks in order: zero, an unreadable wall clock, then strict expiry. Zero
needs no clock. A zero-TTL answer is `InvalidArgument` only on a plain route. -/
def requestTimeCheck (wall : Option Nat) (isProtected : Bool) (req : ServerRequest) :
    Option ServerDecision :=
  if req.ttl == 0 then
    some ⟨.zeroTtl, some .zeroTtl, if isProtected then .silent else .invalidArgument⟩
  else match wall with
    | none => some ⟨.invalidClock, some .clockInvalid, .silent⟩
    | some w => if w > req.createdAt + req.ttl then some ⟨.expired, some .expired, .silent⟩
      else none

/-- Only a fully admitted image can reach the responder. The current table, including
its held slot, is unchanged on every preflight failure. After an undeclared source and a route
that was never set up, the order is the presence and protection encoding of the payload
(`unprotected`) and only then the source's numerical binding. A declared sender whose source
binds no numbers is judged on its image first: the route-fixed preflight, then integrity
(`corrupt`), then an undeclared Data-ID, and only an intact frame with a declared Data-ID ends
as the source-metadata refusal. Malformed source metadata therefore never turns an unprotected
or a corrupt request into `INVALID_ARGUMENT`. With no bound numbers there is no tag, so each of
these refusals is silent (`req~rpc-request-cause~1`, `req~wire-e2e-corrupt-first~1`,
`req~wire-e2e-undeclared-before-mismatch~1`). -/
def screenProtected (rx : Receiver) (req : ServerRequest) : ServerScreen :=
  let stop := earlyScreen req (some rx)
  let invalid := stop ⟨.preflightFailed, some .encoding, .silent⟩
  let absent := stop ⟨.unprotected, some .unprotected, .silent⟩
  let wire := rx.codec.composition
  if rx.responder.role.sender != rawFields req.method then invalid
  else match bindSource rx.current.table.plan (rawFields req.source) with
    | .undeclaredSource => stop undeclared
    | .setup => invalid
    | bound =>
      match req.payload.filter Payload.present with
      | none => absent
      | some p =>
        if p.encoding != wire.encoding then absent
        else match bound with
          | .bound n =>
            match serverPreflight (rx.snapshot n) req.source p with
            | some c => stop ⟨.preflightFailed, some c, .silent⟩
            | none => screenWire rx req n p
          | _ =>
            match wire.preflight req.source p with
            | some c => stop ⟨.preflightFailed, some c, .silent⟩
            | none =>
              if !wire.intact p then stop ⟨.wireRefused .corrupt, some .wireCorrupt, .silent⟩
              else if (unboundFault rx.current.table.plan (field p.bytes 0 4)).isSome then
                stop ⟨.wireRefused .undeclaredDataId, some .wireUndeclaredId, .silent⟩
              else invalid

/-- On a protected route the installed plan's raw declared-sender membership runs first, so an
undeclared caller is counted once as `undeclaredSource`, silently, with no TTL check or cause
(`req~ssr-e2e-undeclared-source-counted~1`, `req~ssr-e2e-undeclared-source-no-ttl-cause~1`,
`req~ssr-e2e-undeclared-source-no-ttl-check~1`). Then the live TTL gate, followed by the
registered path. Missing protected setup fails closed. Plain composition is also installed by
the handler, independent of the packet. -/
def screenServer (wall : Option Nat) (rx : Option Receiver) (plain : PlainWire)
    (req : ServerRequest) : ServerScreen :=
  let stop := earlyScreen req rx
  if rx.any (!·.admitsSource req.source) then stop undeclared
  else match requestTimeCheck wall (rx.isSome || req.protection.isSome) req with
    | some d => stop d
    | none =>
      match rx with
      | some live => screenProtected live req
      | none =>
        if req.protection.isSome then stop ⟨.unprotected, some .unprotected, .silent⟩
        else stop (serverPayloadCheck { req with plain })

end CheckedResponder

/-- Generated response, separate from any submitted request-frame owner. -/
structure ServerAnswer where
  /-- Checked response including message fields, typed body and optional diagnostic. -/
  response : Response
  /-- Echoed client Data-ID, counter and incarnation. -/
  tag : Option RequestTag
  /-- Original wire disposition, absent for an ordinary answer. -/
  wireRefusal : Option (RefusalClass × RefusalKind)
  /-- Reverse binding accepted the answer. -/
  sent : Bool
  /-- Owner ticket already submitted at emission of a refusal answer. -/
  submitted : Option Nat
  deriving DecidableEq, Repr

/-- Distinct received copies have distinct tickets even for identical request IDs. -/
inductive FrameOwner where
  /-- Response on the client route. -/
  | client (route : Uri) (responseId : Nat)
  /-- Request on the server route. -/
  | server (route : Uri) (requestId : Nat)
  deriving DecidableEq, Repr

/-- Whole-frame return service, independent of call slots. Lists are ghost histories. -/
structure Returns where
  /-- Unique per-copy ticket allocator. -/
  next : Nat := 0
  /-- Submitted owners still charged. -/
  charged : List (Nat × FrameOwner) := []
  /-- Actual completed returns. -/
  released : List (Nat × FrameOwner) := []
  deriving DecidableEq, Repr

/-- One handoff per refused arrival. -/
def Returns.submit (b : Returns) (owner : FrameOwner) : Returns :=
  { b with next := b.next + 1, charged := (b.next, owner) :: b.charged }

/-- Completion is idempotent, releasing only the specified charge. -/
def Returns.complete (b : Returns) (ticket : Nat) : Returns :=
  { b with
    charged := b.charged.filter (·.1 != ticket)
    released := b.released ++ b.charged.filter (·.1 == ticket) }

/-! ## System -/

/-- Write `some s` at index `i` in a finite slot table, extending with `none` entries as needed
so arbitrary caller slot keys `i : Nat` are supported with no fixed 2-slot cap. -/
def setSlot : List (Option ProfileSlot) → Nat → ProfileSlot → List (Option ProfileSlot)
  | [], 0, s => [some s]
  | [], i + 1, s => none :: setSlot [] i s
  | _ :: xs, 0, s => some s :: xs
  | x :: xs, i + 1, s => x :: setSlot xs i s

/-- Indexed profile RPC system with arbitrary finite caller slots, dual clock domains, flat and
route-keyed exact ledgers, ordered server admission and completion, and lease-guarded slot reuse. -/
structure ProfileSystem where
  /-- Last valid monotonic sample (never rolled back by ordinary wall-clock adjustments). -/
  monoNow : Nat := 0
  /-- Current wall-clock sample (`none` when last read failed). -/
  wallNow : Option Nat := some 0
  /-- Monotonic tenure counter across slots. -/
  next : Nat := 0
  /-- Finite indexed table of caller slots (arbitrary `Nat` keys, no 2-slot cap). -/
  slotTable : List (Option ProfileSlot) := []
  /-- Independent refused-frame return service. -/
  returns : Returns := {}
  /-- Registered server handler. -/
  method : Option (Uri × ResultType) := none
  /-- Installed protected method and its current sender history. -/
  receiver : Option Receiver := none
  /-- Registered decoder on a plain server. -/
  plain : PlainWire := .serialized 0
  /-- Exact screened request tag held for the executing handler. -/
  handlerTag : Option RequestTag := none
  /-- Currently executing server handler (carrying admitted `ServerRequest`). -/
  handler : Option (ServerRequest × ResultType) := none
  /-- Handed-off outbound requests. -/
  traffic : List Request := []
  /-- Admitted and dispatched server request IDs. -/
  dispatched : List Nat := []
  /-- Server answers emitted (sent or generated-but-unsent). -/
  serverAnswers : List ServerAnswer := []
  /-- Issuer-local response ID allocator, advanced by every server answer. -/
  answerNext : Nat := 0
  /-- Local capacity, transport and admission refusals. -/
  refusals : List UCode := []
  /-- Flat exact refusal ledger outside slots. -/
  ingress : IngressCounters := {}
  /-- Exact tied client counts, indexed by resolved method and full receiving plan. -/
  responseFaults : ResponseRoute → ClientRefusalCause → Nat := fun _ _ => 0
  /-- Method totals across plans, including untied refusals at the presented address. -/
  routeFaults : Uri → FaultCause → Nat := fun _ _ => 0

/-- Look up caller slot `i` in `m.slotTable`. -/
def ProfileSystem.slots (m : ProfileSystem) (i : Nat) : Option ProfileSlot :=
  (m.slotTable[i]?).join

/-- Observable bounded fault counter of `(route, cause)`. -/
def faultObservation (m : ProfileSystem) (u : Uri) (c : FaultCause) : Nat :=
  saturate (m.routeFaults u c)

/-- Expire slot `i` on a failed required deadline-clock read when it is still pending, counting
the expiry once in `deadlineClockFailures` and under the call's resolved method (the retained
response route's method, else the requested one, exactly as `recordClient` keys refusals), with
no frame refusal (`req~ssr-clock-failure-counted~1`, `req~ssr-clock-failure-no-frame-refusal~1`).
-/
def expireIndexOnClockFailure (m : ProfileSystem) (i : Nat) : ProfileSystem :=
  match m.slots i with
  | none => m
  | some s =>
    match s.outcome, s.request with
    | none, some r =>
      { m with
        slotTable := setSlot m.slotTable i (expireSlotOnClockFailure s).1
        ingress := { m.ingress with
          deadlineClockFailures := m.ingress.deadlineClockFailures + 1 }
        routeFaults := bumpFault m.routeFaults
          ((s.responseRoute.map ResponseRoute.method).getD r.method) .deadlineClockFailure }
    | _, _ => m

/-- Expire every still-pending allocated slot in `m.slotTable` once on a failed wall-clock read. -/
def expireAllOnClockFailure (m : ProfileSystem) : ProfileSystem :=
  (List.range m.slotTable.length).foldl expireIndexOnClockFailure m

/-- Apply the step's clock sample: on a readable wall, strictly expire every slot with `D < wall`;
on a failed wall read, expire every still-pending allocated slot once. -/
def closeAllDue (m : ProfileSystem) (clk : ClockSample) : ProfileSystem :=
  let nextMono := match clk.mono with
    | some mn => max m.monoNow mn
    | none => m.monoNow
  match clk.wall with
  | some w =>
    { m with
      monoNow := nextMono
      wallNow := some w
      slotTable := m.slotTable.map (Option.map fun s => closeSlotIfDue s w) }
  | none =>
    expireAllOnClockFailure { m with monoNow := nextMono, wallNow := none }

/-- The next issuer-local response ID. Requests issued by this system use even IDs, so an odd
ID never names one of its own requests (`dsn~up-attributes-id~3`). -/
def ProfileSystem.freshAnswerId (m : ProfileSystem) : Nat := 2 * m.answerNext + 1

/-- Skip the candidate when a remote issuer used that same odd identifier. -/
def ProfileSystem.answerIndex (m : ProfileSystem) (req : Nat) : Nat :=
  if Nat.beq m.freshAnswerId req then m.answerNext + 1 else m.answerNext

/-- The selected odd ID always lies below the next allocator threshold. -/
def ProfileSystem.answerFor (m : ProfileSystem) (req : Nat) : Nat :=
  2 * m.answerIndex req + 1

/-- Record a server answer (sent or unsent) without counting. This is the sole allocation point
for response IDs: the answer receives `answerFor` and the allocator advances. Success,
ordinary error, `InvalidArgument` and control answers therefore never share an ID. The
`reqid` echo, tag and wire disposition are unchanged. -/
def addAnswer (m : ProfileSystem) (a : ServerAnswer) : ProfileSystem :=
  { m with
    serverAnswers := m.serverAnswers ++
      [{ a with response.id := m.answerFor a.response.reqid }]
    answerNext := m.answerIndex a.response.reqid + 1 }

/-- Only submitted owners authorize refusal transmission. The answer uses saved fields
alone. Its send failure is a distinct event, never a second request refusal. -/
def emitReply (m : ProfileSystem) (saved : ReplyState) (ticket : Nat) (reply : ServerReply)
    (canSend : Bool) : ProfileSystem :=
  if !m.returns.charged.contains (ticket, .server saved.method saved.reqId) then m
  else
    let send (status : UCode) (ctl : Option (RefusalClass × RefusalKind)) :=
      let a : Response :=
        ⟨m.freshAnswerId, saved.reqId, saved.method, saved.destination, saved.ttl,
          saved.priority, some (RawCode.ofUCode status), none, none⟩
      let sent := addAnswer m ⟨a, saved.tag, ctl, canSend, some ticket⟩
      if canSend then sent
      else { sent with ingress := { m.ingress with
        serverUnsentAnswers := m.ingress.serverUnsentAnswers + 1 } }
    match reply with
    | .silent => m
    | .invalidArgument => send .invalidArgument none
    | .wireRefusal cls k => send .aborted (some (cls, k))

/-- Count the decision once. Capture only required reply fields, submit the complete owner
and only then send. A silent decision skips the capture and still submits the owner. -/
def refuseRequest (m : ProfileSystem) (req : ServerRequest) (d : ServerDecision)
    (fields : ReplyState) (cause : ServerRefusalCause) (send : Bool) : ProfileSystem :=
  let saved := if d.reply == .silent then none else some fields
  let t := { m with
    refusals := m.refusals ++ [d.verdict.localCode]
    ingress := m.ingress.recordServerRefusal cause
    routeFaults := bumpFault m.routeFaults req.method (.server cause)
    returns := m.returns.submit (.server req.method req.id) }
  match saved with
  | none => t
  | some fields => emitReply t fields m.returns.next d.reply send

/-- Return an unmatched or capacity-refused frame without an extra check debit. -/
def unavailable (m : ProfileSystem) (req : ServerRequest) (why : UCode) : ProfileSystem :=
  { m with
    refusals := m.refusals ++ [why]
    returns := m.returns.submit (.server req.method req.id) }

/-- Check every matched copy before considering handler occupancy or duplicate dispatch. -/
def serverAdmit (m : ProfileSystem) (req : ServerRequest) (reverseCanSend : Bool := true) :
    ServerAdmitVerdict × ProfileSystem :=
  match m.method with
  | none => (.unmatched, unavailable m req .notFound)
  | some (u, k) =>
    if req.method != u then (.unmatched, unavailable m req .failedPrecondition)
    else
      let q := screenServer m.wallNow m.receiver m.plain req
      let next := { m with receiver := q.next }
      match q.decision.cause with
      | some c =>
        (q.decision.verdict, refuseRequest next req q.decision q.saved c reverseCanSend)
      | none =>
        if m.handler.isSome then (.unmatched, unavailable next req .resourceExhausted)
        else if m.dispatched.contains req.id then
          (.unmatched, unavailable next req .failedPrecondition)
        else (.admitted, { next with
          handler := some (req, k), handlerTag := q.saved.tag
          dispatched := m.dispatched ++ [req.id] })

/-- Capacity outcome of a request that passes every ordered check but cannot be handed to the
handler: the handler is busy (`RESOURCE_EXHAUSTED`) or the request ID was already dispatched
(`FAILED_PRECONDITION`). `none` for an unmatched request, a refused request and a dispatchable
one. -/
def capacityDrop (m : ProfileSystem) (req : ServerRequest) : Option UCode :=
  match m.method with
  | none => none
  | some (u, _) =>
    if req.method != u then none
    else if (screenServer m.wallNow m.receiver m.plain req).decision.cause.isSome then none
    else if m.handler.isSome then some .resourceExhausted
    else if m.dispatched.contains req.id then some .failedPrecondition
    else none

/-- Checked server admission. A request that the ordered checks would admit but that capacity
drops was never delivered, so it commits nothing to the installed receiver: the frame is
returned from the pre-commit state and the same request can be admitted when it is offered
again. Every other request takes the ordered admission `serverAdmit` unchanged, including the
refusals that commit their screened stamp. `stepProfile` dispatches through this entry
(`req~ssr-peer-rpc-check-order~2`). -/
def serverAdmitChecked (m : ProfileSystem) (req : ServerRequest) (reverseCanSend : Bool := true) :
    ServerAdmitVerdict × ProfileSystem :=
  match capacityDrop m req with
  | some why => (.unmatched, unavailable m req why)
  | none => serverAdmit m req reverseCanSend

/-- The neutral typed writer preserves Empty versus record results and optional diagnostics.
An invalid handler result cannot generate a response. `addAnswer` replaces the writer's
request-derived ID with this issuer's next fresh response ID. -/
def serverComplete (m : ProfileSystem) (result : Finish) (reverseCanSend : Bool := true) :
    ProfileSystem :=
  match m.handler with
  | none => { m with refusals := m.refusals ++ [.failedPrecondition] }
  | some (req, kind) =>
    let r : Request :=
      ⟨req.id, req.createdAt, req.method, req.source, req.ttl, req.priority, none,
        m.handlerTag.isSome, req.allowAbsent⟩
    match answer UPProtocol.Wires.Protobuf.statusCodec r kind result with
    | none => { m with refusals := m.refusals ++ [.invalidArgument] }
    | some a =>
      addAnswer { m with handler := none, handlerTag := none }
        ⟨a, m.handlerTag, none, reverseCanSend, none⟩

/-- One refusal with three views. Untied frames contribute only to the flat and
presented-address totals. A tie also identifies the exact receiving route. -/
def recordClient (m : ProfileSystem) (presented : Uri) (route : Option ResponseRoute)
    (c : ClientRefusalCause) : ProfileSystem :=
  { m with
    ingress := m.ingress.recordClientRefusal c
    routeFaults := bumpFault m.routeFaults ((route.map ResponseRoute.method).getD presented)
      (.client c)
    responseFaults := fun q why =>
      if route = some q ∧ why = c then m.responseFaults q why + 1 else m.responseFaults q why }

/-- Deciding refusal cause of an arrival, stated from the tie and the tied-response checks
(`none` = accepted: the call completed or recorded a verified advisory). -/
def arrivalCause (m : ProfileSystem) (i : Nat) (generation : Nat) (ev : ArrivalEvidence) :
    Option ClientRefusalCause :=
  match checkTenureTie (m.slots i) generation ev with
  | .late => some .late
  | .preSend => some .preSend
  | .unrelated => some .unrelated
  | .peerMismatch => some .peerTieMismatch
  | .tied r =>
    match m.slots i with
    | none => some .unrelated
    | some s => (applyTiedResponse s r ev m.wallNow).2

/-- Only a successful tie selects the pre-submission route of this tenure. -/
def arrivalRoute (slot : Option ProfileSlot) : TieResult → Option ResponseRoute
  | .tied _ => slot.bind ProfileSlot.responseRoute
  | _ => none

/-- One debit on the identified route per refusal. Frame return retains the packet's
identity independently of the ledger key. -/
def deliverIngress (m : ProfileSystem) (i : Nat) (generation : Nat)
    (ev : ArrivalEvidence) : ProfileSystem :=
  let tie := checkTenureTie (m.slots i) generation ev
  let refuse (t : ProfileSystem) (c : ClientRefusalCause) :=
    let owner := FrameOwner.client ev.response.source ev.response.id
    recordClient { t with returns := t.returns.submit owner } ev.response.source
      (arrivalRoute (m.slots i) tie) c
  match tie with
  | .late => refuse m .late
  | .preSend => refuse m .preSend
  | .unrelated => refuse m .unrelated
  | .peerMismatch => refuse m .peerTieMismatch
  | .tied r =>
    match m.slots i with
    | none => refuse m .unrelated
    | some s =>
      let (s', refusal?) := applyTiedResponse s r ev m.wallNow
      let result := settleClaim s' ev m.wallNow
      let m1 := { m with slotTable := setSlot m.slotTable i result }
      match refusal? with
      | none => m1
      | some cause => refuse m1 cause

/-- Runtime events on `ProfileSystem`. -/
inductive ProfileEvent where
  /-- Allocate an empty slot or reuse a terminal slot after lease and owner release. -/
  | invoke (index : Nat) (i : Invocation) (expectedPeer : Option PeerTie := none)
      (binding : Binding := {})
  /-- The binding completed return of a previously submitted whole frame. -/
  | returnFrame (ticket : Nat)
  /-- Execute a caller/lifecycle slot action (never a response arrival). -/
  | act (index : Nat) (generation : Nat) (a : ProfileAction)
  /-- Deadline timer wakeup: only the step's strict expiry applies (no expiry at `wall = D`). -/
  | closeDue
  /-- Register method handler. -/
  | register (u : Uri) (kind : ResultType)
  /-- Ordered server request admission & dispatch, through `serverAdmitChecked`. -/
  | serverAdmit (req : ServerRequest) (reverseCanSend : Bool := true)
  /-- Complete the active server handler and record sent/unsent answer. -/
  | serverComplete (result : Finish) (reverseCanSend : Bool := true)
  /-- Single external response arrival path through `deliverIngress`. -/
  | deliver (index : Nat) (generation : Nat) (ev : ArrivalEvidence)

/-- Advance the profile system at raw dual clock sample `raw`.
The sample is first normalized (`ClockSample.normalize`): a monotonic value that steps back is a
failed monotonic read and NEVER discards the step; an ordinary wall-clock adjustment is never
treated as monotonic rollback. Then strictly past the wall deadline (`D < wall`), or on a failed
wall read (`raw.wall = none`), every due pending call closes FIRST before the event acts. A
concurrent failed deadline read is thus ordered before an arrival in the same step: the call
expires first and the arrival counts as late. -/
def stepProfile (m : ProfileSystem) (raw : ClockSample) (e : ProfileEvent) : ProfileSystem :=
  let t := closeAllDue m (raw.normalize m.monoNow)
  match e with
  | .returnFrame ticket => { t with returns := t.returns.complete ticket }
  | .invoke i args expPeer binding =>
    match t.wallNow with
    | none => { t with refusals := t.refusals ++ [.unavailable] }
    | some w =>
      if (t.slots i).all slotAvailable then
        let s := beginProfileCall t.next (2 * t.next) w args expPeer binding
        { t with
          next := t.next + 1
          slotTable := setSlot t.slotTable i s }
      else { t with refusals := t.refusals ++ [.resourceExhausted] }
  | .act i gen a =>
    match t.slots i with
    | none => t
    | some s =>
      let s' := match t.wallNow with
        | some w => driveProfile s gen w a
        | none => driveProfileUnclocked s gen a
      let transmit := !s.sent && s'.sent
      { t with
        slotTable := setSlot t.slotTable i s'
        traffic := t.traffic ++ (if transmit then s'.request.toList else []) }
  | .closeDue => t
  | .register u k =>
    if !u.method then { t with refusals := t.refusals ++ [.invalidArgument] }
    else if t.handler.isSome || t.method.isSome then
      { t with refusals := t.refusals ++ [.resourceExhausted] }
    else { t with method := some (u, k) }
  | .serverAdmit req revOk => (serverAdmitChecked t req revOk).2
  | .serverComplete res revOk => serverComplete t res revOk
  | .deliver i gen ev => deliverIngress t i gen ev

/-- Instant execution: observe `clk` and run every event at `clk` in caller order. An empty
instant still observes `clk` via `stepProfile m clk .closeDue` so pending calls strictly past `D`
or under a failed wall-clock read expire immediately. Expiry is strict, so timer order within
an instant at `wall ≤ D` cannot expire a pending call. At equality a qualifying terminal event
such as abandonment can precede acceptance. Splitting or merging equal-time batches without
reordering events gives the same result, including empty batches (`stepInstant_append`). -/
def stepInstant (m : ProfileSystem) (clk : ClockSample) (events : List ProfileEvent) :
    ProfileSystem :=
  match events with
  | [] => stepProfile m clk .closeDue
  | _ => events.foldl (fun st ev => stepProfile st clk ev) m

/-- Execute a finite trace of timestamped profile RPC events. -/
def runProfile (es : List (ClockSample × ProfileEvent)) : ProfileSystem :=
  es.foldl (fun m e => stepProfile m e.1 e.2) {}

/-- Execute a finite trace of instants. -/
def runProfileInstants (instants : List (ClockSample × List ProfileEvent)) : ProfileSystem :=
  instants.foldl (fun m inst => stepInstant m inst.1 inst.2) {}

/-- Only ordinary error rows have a diagnostic grammar. Reject oversize details before
reading any bytes. A control row never runs the application decoder. -/
def readDetail (decode : UPProtocol.Execution.Bytes → Option ReceivedStatus)
    (bound row : Nat) (body : Option UPProtocol.Execution.Bytes) : Option ReceivedStatus :=
  if row = 1 then body.bind fun bs => if bs.length ≤ bound then decode bs else none
  else none

/-- Plain admission with a negotiated diagnostic reader. Ordinary non-OK rows use
only their outer status and the retained, bounded detail. -/
def checkPlainWith (decode : UPProtocol.Execution.Bytes → Option ReceivedStatus)
    (bound : Nat) (binding : Binding) (r : Request) (ev : ArrivalEvidence)
    (wall : Option Nat) : ResponseVerdict :=
  if ev.response.code.getD 0 != 0 then
    if ev.response.parsed == readDetail decode bound 1 ev.response.body then .terminal
    else .refused .wireCorrupt
  else checkPlain binding r ev wall

end UPProtocol.Profile.Execution.Rpc
