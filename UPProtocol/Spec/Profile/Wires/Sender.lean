import UPProtocol.Spec.Wires.Identity
import UPProtocol.Spec.Wires.Native
import UPProtocol.Spec.Wires.Profile
import UPProtocol.Spec.Wires.Serialized

/-!
# Profile role-bound E2E sender construction

Owns, and: sender construction indexed by a coherent
originating role. Construction checks the declared locality, the sending route key (kind,
resource range and applicable fixed sink) and the kind-specific sending-tuple coherence by name
before deriving the expected Data-ID, so the permissive receive-side derivation domain never
admits an incoherent sender. Response roles construct no sequence sender (servers echo the
request); they get a separate echo responder. Unavailable initialization readings are named
failures. Every emission derives its header family from the role.

## Main definitions

`SendingRole`, `SenderSetupError`, `coherent`, `BoundSender`, `openBoundSender`,
`sendSerializedBound`, `emitNativeBound`, `BoundResponder`, `openBoundResponder`,
`replySerializedBound`, `replyNativeBound`.

## Main theorems

See `UPProtocol.Thm.Profile.Wires.Sender`.

## up-spec References

* `safety/requirements/up-rust/up-l1/wires/e2e/expected-data-id-and-setup.adoc`
* `safety/requirements/up-rust/up-l1/wires/e2e/sending-state-and-counters.adoc`
  * `req~ssr-e2e-counter-per-encode~1`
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
  configured : Locality
  deriving DecidableEq, Repr

/-- Named construction failures for a role-bound sender. Every refusal names the role, the
route and the cause, so two different routes never produce the same failure. -/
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
    | some loc =>
      if !validRouteKey role.key then bad .invalidTuple
      else if !coherent role.key role.sender then bad .incoherentResource
      else if required role.key role.sender && context role.configured != some loc then
        .error (.authorityMismatch role.role role.key)
      else .ok ()

/-- Construct a role-bound sender. Checks locality, route key and tuple coherence by name,
refuses a response role, derives the role's Data-ID, compares any `suppliedID` (naming the
mismatch), and samples start and entropy, refusing an unavailable reading by name (
). -/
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
derived from the role, never supplied ; the ID binding is preserved. -/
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

/-- Emit a serialized reply whose server field is the responder's derived ID. -/
def replySerializedBound {α : Type} (d : Serialized.Composition α) (r : BoundResponder)
    (reply : Reply) (input : Serialized.Body α) (available : Bool) : Except SendError Bytes :=
  Serialized.emitReply d {reply with server := r.derivedID} input available

/-- Emit a native reply whose server field is the responder's derived ID. -/
def replyNativeBound (a : Native.Agreement) (r : BoundResponder) (reply : Reply)
    (body : Option Bytes) : Except SendError Bytes :=
  Native.emitReply a {reply with server := r.derivedID} body

end UPProtocol.Profile.Wires.Sender
