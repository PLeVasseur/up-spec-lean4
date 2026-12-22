import UPProtocol.Spec.Profile.Wires.Native
import UPProtocol.Spec.Profile.Wires.Serialized
import UPProtocol.Spec.Wires.Identity
import UPProtocol.Spec.Wires.Native
import UPProtocol.Spec.Wires.Profile
import UPProtocol.Spec.Wires.Serialized

/-!
# Profile role-bound E2E sender construction

Sender construction is indexed by a coherent originating role.
Construction checks the declared locality, the sending route key (kind,
resource range and applicable fixed sink) and the kind-specific sending-tuple coherence by name
before deriving the expected Data-ID, so the permissive receive-side derivation domain never
admits an incoherent sender. Response roles construct no sequence sender (servers echo the
request). A reply uses a checked request to the same canonical service and method.
A wire refusal can require a specific reply row. Unavailable initialization readings are named
failures. Every emission derives its header family from the role.

## Main definitions

`SendingRole`, `SenderSetupError`, `coherent`, `BoundSender`, `openBoundSender`,
`sendSerializedBound`, `emitNativeBound`, `BoundResponder`, `openBoundResponder`,
`RequestInput`, `checkRequest`, `RequestTag`, `replySerializedBound`, `replyNativeBound`.

## Main theorems

See `UPProtocol.Thm.Profile.Wires.Sender`.

## up-spec References

* `safety/requirements/up-rust/up-l1/wires/e2e/expected-data-id-and-setup.adoc`
* `safety/requirements/up-rust/up-l1/wires/e2e/sending-state-and-counters.adoc`
  * `req~ssr-e2e-counter-per-encode~1`
* `safety/requirements/up-rust/up-l1/wires/e2e/data-id-derivation.adoc`
  * `req~ssr-e2e-data-id-one-function~1`
* `safety/requirements/up-rust/up-l1/wires/e2e/rpc-method-headers.adoc`
  * `req~ssr-e2e-response-server-id~1`, `req~ssr-e2e-response-source-id-echoed~1`
  * `req~ssr-e2e-response-counter-echoed~1`, `req~ssr-e2e-response-incarnation-echoed~1`
* `safety/requirements/up-rust/up-l2/api/rpc-server-refusals-and-sets.adoc`
  * `req~ssr-peer-rpc-answer-tagged~1`, `req~ssr-peer-rpc-pre-e2e-not-answered~1`
  * `req~ssr-peer-rpc-undeclared-data-id-answered~1`
* `up-l1/wires/e2e-profile-v1/data-id-derivation.adoc`
* `up-l1/wires/e2e-profile-v1/sender-membership.adoc`
* `up-l1/wires/e2e-profile-v1/common-header-and-crc.adoc`
-/

namespace UPProtocol.Profile.Wires.Sender

open UPProtocol.Wires
open UPProtocol.Wires.E2E

/-- Sending role declaration used to derive and bind a sender's Data-ID. -/
structure SendingRole where
  /-- Sending role label. -/
  role : String
  /-- Route key with kind, resource, applicable fixed sink and explicit locality. -/
  key : RouteKey
  /-- Uncompleted sender address. -/
  sender : RawSource
  /-- Independently configured authority at this sender. -/
  configured : Configured
  deriving DecidableEq, Repr

/-- Named construction failures for a role-bound sender. Locality, route, role and reading
failures carry role and route. ID mismatches carry role and both IDs. Width failures
carry only the underlying sending error. -/
inductive SenderSetupError where
  /-- Locality, route key, sending-tuple coherence or derivation domain refused, by cause. -/
  | invalidRole (role : String) (route : RouteKey) (cause : Problem)
  /-- Configured authority disagrees with declared locality on an empty-input relation. -/
  | authorityMismatch (role : String) (route : RouteKey)
  /-- A response role has no sequence sender: a server echoes the request. -/
  | echoRole (role : String) (route : RouteKey)
  /-- The initialization start or entropy reading was unavailable. -/
  | readingUnavailable (role : String) (route : RouteKey)
  /-- Supplied Data-ID disagrees with the role-derived Data-ID. -/
  | idMismatch (role : String) (expected supplied : Nat)
  /-- Underlying width check failed (start, entropy or dataID). -/
  | widthError (err : SendError)
  deriving DecidableEq, Repr

/-- Kind-specific sending-tuple coherence, the same equality the receiver enforces for a
declared relation: a request's fixed sink names the route method, and every other kind's
source resource is the route resource. -/
def coherent (k : RouteKey) (s : RawSource) : Bool :=
  let resource := if k.kind == .request then (k.sink.map RawSource.resource).getD 0
    else s.resource
  decide (resource = (k.resource : Int))

/-- Header family an originating role emits: Publish and Notification share the topic header,
Request uses the request header. Responses are echoes and have no originating family. -/
def family (k : RouteKey) : Kind := Replay.incoming k

/-- A sender bound to a coherent originating role and its derived Data-ID. The private
constructor prevents constructing a sender with an arbitrary ID or an incoherent tuple. -/
structure BoundSender where
  private mk ::
  /-- Verified sending role. -/
  role : SendingRole
  /-- Role-derived 32-bit Data-ID. -/
  derivedID : Nat
  /-- Underlying sequence originator. -/
  sender : E2E.Sender
  /-- Proof that the sender's Data-ID equals the role-derived ID. -/
  idBound : sender.dataID.toNat = derivedID
  /-- Proof that `derivedID` came from `deriveID role.key role.sender`. -/
  derivedProof : deriveID role.key role.sender = some derivedID
  /-- The sending route key is valid for its kind. -/
  routeValid : validRouteKey role.key = true
  /-- The sending tuple is coherent. -/
  tupleCoherent : coherent role.key role.sender = true
  /-- The role originates frames; responses use `BoundResponder`. -/
  originates : role.key.kind ≠ .response

/-- Shared role checks before derivation: locality, route key, coherence and authority. -/
def checkRole (role : SendingRole) : Except SenderSetupError Unit :=
  let bad := fun c => Except.error (SenderSetupError.invalidRole role.role role.key c)
  if role.key.locality = .missing then bad .missingLocality
  else match context role.key.locality with
    | none => bad .invalidLocality
    | some _ =>
      if !validRouteKey role.key then bad .invalidTuple
      else if !coherent role.key role.sender then bad .incoherentResource
      else if required role.key role.sender then
        match authorityAgreement role.configured role.key.locality with
        | .error why => bad why
        | .ok false => .error (.authorityMismatch role.role role.key)
        | .ok true => .ok ()
      else .ok ()

/-- Construct a role-bound sender. Checks locality, route key and tuple coherence by name,
refuses a response role, derives the role's Data-ID, compares any `suppliedID` (naming the
mismatch), and samples start and entropy, naming unavailable readings. -/
def openBoundSender (role : SendingRole) (suppliedID : Option Nat) (start entropy : Option Nat) :
    Except SenderSetupError BoundSender :=
  match checkRole role with
  | .error e => .error e
  | .ok () =>
    if hResp : role.key.kind = .response then .error (.echoRole role.role role.key)
    else if hKey : validRouteKey role.key = false then
      .error (.invalidRole role.role role.key .invalidTuple)
    else if hCoh : coherent role.key role.sender = false then
      .error (.invalidRole role.role role.key .incoherentResource)
    else
      match hDer : deriveID role.key role.sender with
      | none => .error (.invalidRole role.role role.key .invalidTuple)
      | some expected =>
        if suppliedID.any (· ≠ expected) then
          .error (.idMismatch role.role expected (suppliedID.getD expected))
        else
          match start, entropy with
          | some st, some en =>
            match newSender expected st en with
            | .error e => .error (.widthError e)
            | .ok snd =>
              if hEq : snd.dataID.toNat = expected then
                .ok ⟨role, expected, snd, hEq, hDer, by simpa using hKey,
                  by simpa using hCoh, hResp⟩
              else .error (.widthError .dataID)
          | _, _ => .error (.readingUnavailable role.role role.key)

/-- Emit a protected serialized frame using a role-bound sender. The composition's header
family must be the role's family, so a Publish role can never emit a request header.
The ID binding is preserved across the updated sender state. -/
def sendSerializedBound {α : Type} (d : Serialized.Composition α) (bs : BoundSender)
    (v : α) (available : Bool) : BoundSender × Except SendError Bytes :=
  if d.kind ≠ family bs.role.key then (bs, .error .encoding)
  else
    let (next, res) := Serialized.sendProtected d bs.sender v available
    if hEq : next.dataID.toNat = bs.derivedID then
      (⟨bs.role, bs.derivedID, next, hEq, bs.derivedProof, bs.routeValid, bs.tupleCoherent,
        bs.originates⟩, res)
    else (bs, .error .dataID)

/-- Reserve and emit a protected native frame using a role-bound sender. The request flag is
derived from the role. The ID binding is preserved. -/
def emitNativeBound (a : Native.Agreement) (bs : BoundSender) (body : Bytes) :
    BoundSender × Except SendError Bytes :=
  match reserve bs.sender with
  | .error e => (bs, .error e)
  | .ok locked =>
    let (next, res) := Native.emitValue a locked (family bs.role.key == .request) body
    if hEq : next.dataID.toNat = bs.derivedID then
      (⟨bs.role, bs.derivedID, next, hEq, bs.derivedProof, bs.routeValid, bs.tupleCoherent,
        bs.originates⟩, res)
    else (bs, .error .dataID)

/-- A server's response identity: a coherent Response role and its derived Data-ID. It has no
counter; every reply echoes the request stamp. -/
structure BoundResponder where
  private mk ::
  /-- Verified response role. -/
  role : SendingRole
  /-- Role-derived 32-bit server Data-ID. -/
  derivedID : Nat
  /-- The derived ID is representable. -/
  bounded : derivedID < 2^32
  /-- Proof that `derivedID` came from `deriveID role.key role.sender`. -/
  derivedProof : deriveID role.key role.sender = some derivedID
  /-- The role is a response role. -/
  responds : role.key.kind = .response

/-- Construct a server echo responder under the same named role checks. -/
def openBoundResponder (role : SendingRole) (suppliedID : Option Nat) :
    Except SenderSetupError BoundResponder :=
  match checkRole role with
  | .error e => .error e
  | .ok () =>
    if hResp : role.key.kind = .response then
      match hDer : deriveID role.key role.sender with
      | none => .error (.invalidRole role.role role.key .invalidTuple)
      | some expected =>
        if suppliedID.any (· ≠ expected) then
          .error (.idMismatch role.role expected (suppliedID.getD expected))
        else if hB : expected < 2^32 then .ok ⟨role, expected, hB, hDer, hResp⟩
        else .error (.widthError .dataID)
    else .error (.invalidRole role.role role.key .routeMismatch)

/-- Only the result, status and refusal-kind octet are selectable. -/
structure ReplyRow where
  /-- Method result. -/
  result : Nat
  /-- Protected status. -/
  status : UCode
  /-- Control refusal kind or zero. -/
  refusal : Nat

/-- The request's fixed sink expressed as a response source. Compare canonical bytes
before hashing, including authority completion, entity, instance, version and method. -/
def invokedService (k : RouteKey) : Option Bytes :=
  k.sink.bind fun dest => tuple ⟨.response, k.resource, none, k.locality⟩ dest

/-- A responder may answer only requests to its own canonical method endpoint. -/
def corresponding (r : BoundResponder) (k : RouteKey) : Bool :=
  k.kind == .request && k.resource == r.role.key.resource &&
    (invokedService k).any fun bs => decide (tuple r.role.key r.role.sender = some bs)

/-- A complete ingress observation. The table is supplied separately as checked setup.
Native admission includes the actual operation verdict and copy observation. -/
inductive RequestInput where
  /-- Serialized request with its physical encoding, presence and decoder availability. -/
  | serialized {α : Type} (d : Serialized.Composition α) (a : Replay.Arrival)
      (outer : Nat) (present available : Bool)
  /-- Native request including the binding's acquisition and writer evidence, and the live
  destination ledger of the responder's copy custody. -/
  | native (ctx : Native.ProfileContext) (a : Native.Agreement) (f : Native.Frame)
      (operation : Unit → Bool) (copy : Native.CopyObservation)
      (live : UPProtocol.Wires.Native.DestinationLedger)

/-- The live copy-destination ledger an observation carries (none for a serialized request). -/
def RequestInput.ledger : RequestInput → UPProtocol.Wires.Native.DestinationLedger
  | .serialized .. => []
  | .native _ _ _ _ _ live => live

private def invalidRow : ReplyRow := ⟨1, .invalidArgument, 0⟩

/-- The wire's refusal fixes the reply row using the slot state before this judgment. -/
private def refusedTag (t : Replay.Table) (bs : Bytes) (why : Replay.Cause) :
    Option (Bytes × Option ReplyRow) :=
  let id := field bs 0 4
  match Rpc.profileAnswer (t.policy id) (t.cells id) (stamp bs) why with
  | .silent => none
  | .invalidArgument => some (bs, some invalidRow)
  | .control final kind => some (bs, some ⟨if final then 2 else 3, .aborted, kind⟩)

/-- Select only answerable wire outcomes. A copy route takes the tag from its private
image. Corruption, identity mismatch and all failures before wire entry give no tag. A native
request is judged by the checked transition against the responder's live destination ledger, so
a refused peer ABI or a held or deferred copy destination is refused before any copy pass. A
serialized request is received through the checked bounded receive, so a committed frame beyond
the inner input bound is answered with the invalid-argument row before any decoder runs
(`req~wire-serialized-invalid-input-refused~1`). -/
def screenRequest (t : Rpc.RustTable) : RequestInput → Option (Bytes × Option ReplyRow)
  | .serialized d a outer present available =>
    let del := Serialized.receiveValueBoundedChecked d t a outer present available
    match del.receipt.stage with
    | .committed j =>
      match j.refusal with
      | some why => refusedTag t.table a.payload why
      | none => match del.readback with
        | some (.ok _) => some (a.payload, none)
        | some (.error _) => some (a.payload, some invalidRow)
        | none => none
    | .contended => refusedTag t.table a.payload .contended
    | .integrity .undeclaredID => some (a.payload, some invalidRow)
    | _ => none
  | .native ctx a f op copy live => do
    let tr := Native.transitionChecked ctx (.ingress t) a f none op none none copy live
    guard (tr.report.probes.wireInvocations = 1)
    let bs ← match a.path with
      | .direct _ => some f.packet.bytes
      | .copy .. => tr.image.map (·.image)
    match tr.report.outcome with
    | .ok .requestValue => some (bs, none)
    | .error (.wire .undeclaredID) => some (bs, some invalidRow)
    | .error (.replay why) => refusedTag t.table bs why
    | _ => none

/-- Evidence indexes the whole screened observation, including its service and checked plan.
Even two observations with identical payload octets can have different admission results. -/
def CheckedRequest (r : BoundResponder) (t : Rpc.RustTable) (input : RequestInput)
    (bs : Bytes) (required : Option ReplyRow) : Prop :=
  corresponding r t.table.plan.key = true ∧ screenRequest t input = some (bs, required)

/-- The wire tag for one exact request and responder, including any mandatory refusal row. -/
structure RequestTag (r : BoundResponder) where
  /-- Setup-checked table before processing the request. -/
  table : Rpc.RustTable
  /-- Screened request, including its outer metadata. -/
  input : RequestInput
  /-- The bytes judged by the wire. -/
  val : Bytes
  /-- Refusals prescribe the response independently of application input. -/
  required : Option ReplyRow
  /-- Endpoint and admission evidence for these bytes. -/
  checked : CheckedRequest r table input val required

/-- Obtain a tag only from a matching route and an answerable screened request. -/
def checkRequest (r : BoundResponder) (t : Rpc.RustTable) (input : RequestInput) :
    Option (RequestTag r) :=
  if route : corresponding r t.table.plan.key then
    match h : screenRequest t input with
    | some (bs, row) => some ⟨t, input, bs, row, route, h⟩
    | none => none
  else none

/-- Bind server ID, request data ID and both full-width stamp components before encoding.
A mandatory refusal row overrides the caller's row, so a value body then fails encoding. -/
def boundReply (r : BoundResponder) (tag : RequestTag r) (row : ReplyRow) : Reply :=
  let selected := tag.required.getD row
  ⟨r.derivedID, field tag.val 0 4, stamp tag.val,
    selected.result, selected.status, selected.refusal⟩

/-- Emit a serialized reply using the corresponding request. -/
def replySerializedBound {α : Type} (d : Serialized.Composition α) (r : BoundResponder)
    (tag : RequestTag r) (row : ReplyRow) (input : Serialized.Body α)
    (available : Bool) : Except SendError Bytes :=
  Serialized.emitReply d (boundReply r tag row) input available

/-- Emit a native reply using the corresponding request. A header-only row takes no body. -/
def replyNativeBound (a : Native.Agreement) (r : BoundResponder) (tag : RequestTag r)
    (row : ReplyRow) (body : Option Bytes) : Except SendError Bytes :=
  Native.emitReply a (boundReply r tag row) body

end UPProtocol.Profile.Wires.Sender
