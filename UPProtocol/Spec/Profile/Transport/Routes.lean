import UPProtocol.Spec.Profile.Transport.Metadata
import UPProtocol.Spec.Transport.Routes

/-!
# Profile route admission, receive minima and typed read events

Owns the Rust-profile route setup refinement and typed encoding-mismatch
observation above neutral `UPProtocol.Spec.Transport.Routes`.

## Main definitions

`ProfileSetting`, `ProfileDiagnosis`, `minimumSupported`, `effectiveRoute`,
`prepareProfile`, `setupProfile`, `ProfileHandle`, `admitProfileRoute`, `ReadEvent`,
`ObservedRead`, `readFrameObserved`, `readFrameProfile`.

## Main theorems

See `UPProtocol.Thm.Profile.Transport.Routes` for proofs of `receive_min_zero_enforced`,
`send_only_pa4_preserved`, `zero_native_requires_zero_length`,
`admitted_profile_has_valid_message`, `mismatch_distinct_from_absence`,
`completion_unique_per_ticket`, `shared_slot_two_completions_one_reclaim`.

## up-spec References

* `safety/requirements/up-rust/up-l1/payload-paths/route-admission-and-refusals.adoc`
* `safety/requirements/up-rust/up-l1/bindings/interface/binding-scope-and-qos.adoc`
  * `req~ssr-binding-setting-refused-in-preparation~1`
* `safety/requirements/up-rust/up-l1/payload-paths/encoding-comparison.adoc`
* `safety/requirements/up-rust/up-l1/payload-paths/payload-presence.adoc`
-/

namespace UPProtocol.Profile.Transport.Routes

open UPProtocol.Transport
open UPProtocol.Profile.Transport.Metadata

/-- Profile-level diagnostic naming either a neutral setting or an incapable receive
minimum. -/
inductive ProfileSetting where
  /-- Delegated neutral transport setting failure. -/
  | core (setting : Setting)
  /-- Binding cannot satisfy the derived minimum payload length for this wire and direction. -/
  | receiveMinimum (requiredMinimum : Nat)
  deriving DecidableEq

/-- Profile-level setup diagnosis naming route, status code and failed setting. -/
structure ProfileDiagnosis where
  /-- Refused route identity. -/
  route : Nat
  /-- Refusal status code. -/
  code : UCode
  /-- Failed setting, carrying required minimum bytes when applicable. -/
  setting : ProfileSetting
  deriving DecidableEq

/-- Whether the route and capability support the derived minimum payload length for the
configured wire, direction, and optional numeric serialized sender minimum (
). A zero-sized native layout requires `c.zeroLength = true` regardless of direction,
and any derived minimum must fit within `r.maxBytes` and `c.maxBytes`. -/
def minimumSupported (dir : Direction) (r : Route) (c : Capability)
    (senderMin : Option Nat := none) : Bool :=
  let minBytes := wireMinimum r.wire dir r.zeroLength senderMin
  minBytes ≤ r.maxBytes && minBytes ≤ c.maxBytes &&
  match r.wire with
  | .native _ size _ => size != 0 || c.zeroLength
  | .serialized =>
    if dir.hasReceiver then
      minBytes == 0 && c.zeroLength
    else
      (minBytes != 0 || c.zeroLength) && (!r.zeroLength || minBytes == 0)

/-- Effective route derived from direction, declared route, and optional serialized sender
minimum. Serialized receivers and zero-sized native routes enable
`zeroLength = true` so the required 0-byte present value is admitted. -/
def effectiveRoute (dir : Direction) (r : Route) (senderMin : Option Nat := none) : Route :=
  match r.wire with
  | .serialized =>
    if dir.hasReceiver then { r with zeroLength := true }
    else match senderMin with
      | some 0 => { r with zeroLength := true }
      | some (_ + 1) => { r with zeroLength := false }
      | none => r
  | .native _ size _ =>
    if size == 0 then { r with zeroLength := true } else r

/-- Profile preparation checks the derived wire/direction minimum first, refusing an
incapable binding with route and required minimum named. -/
def prepareProfile (dir : Direction) (r : Route) (c : Capability)
    (senderMin : Option Nat := none) : Option ProfileDiagnosis :=
  let minBytes := wireMinimum r.wire dir r.zeroLength senderMin
  if !minimumSupported dir r c senderMin then
    some ⟨r.number, .invalidArgument, .receiveMinimum minBytes⟩
  else
    (prepare (effectiveRoute dir r senderMin) c).map fun d =>
      ⟨d.route, d.code, .core d.setting⟩

/-- Profile element setup composes preparation with neutral setup on the effective route
Preserves PA4 send-only routes with `zeroLength = false`. -/
def setupProfile (dir : Direction) (r : Route) (c : Capability)
    (senderMin : Option Nat := none) : Option ProfileDiagnosis :=
  let minBytes := wireMinimum r.wire dir r.zeroLength senderMin
  if !minimumSupported dir r c senderMin then
    some ⟨r.number, .invalidArgument, .receiveMinimum minBytes⟩
  else
    (setup (effectiveRoute dir r senderMin) c).map fun d =>
      ⟨d.route, d.code, .core d.setting⟩

/-- Admitted profile route handle tying its underlying neutral handle directly to the
effective route derived from `direction`, `declared`, and `senderMin`. -/
structure ProfileHandle where
  /-- Direction fixed at setup. -/
  direction : Direction
  /-- Original route declaration. -/
  declared : Route
  /-- Optional numeric serialized sender minimum declared at setup. -/
  senderMin : Option Nat := none
  /-- Underlying admitted neutral handle on the effective route. -/
  core : Handle
  /-- Dependent evidence tying `core.route` to the derived effective route. -/
  routeEq : core.route = effectiveRoute direction declared senderMin
  /-- Profile setup evidence. -/
  admitted : setupProfile direction declared core.capability senderMin = none

/-- Admit a profile route only when both profile minimum and neutral setup pass. -/
def admitProfileRoute (dir : Direction) (r : Route) (c : Capability)
    (senderMin : Option Nat := none) : Option ProfileHandle :=
  if h : setupProfile dir r c senderMin = none then
    match admitRoute (effectiveRoute dir r senderMin) c with
    | some handle =>
      if hEq : handle.route = effectiveRoute dir r senderMin ∧ handle.capability = c then
        some ⟨dir, r, senderMin, handle, hEq.1, hEq.2 ▸ h⟩
      else none
    | none => none
  else none

/-- Typed observation event separating encoding mismatch from payload absence. -/
inductive ReadEvent where
  /-- Frame passed admission and optional typed decode. -/
  | accepted
  /-- Frame rejected by route acceptance predicate. -/
  | routeRejected
  /-- Typed read skipped decoding because payload was absent (distinct from mismatch). -/
  | payloadAbsent
  /-- Typed read skipped decoding because encoding mismatched the route. -/
  | encodingMismatch (expected : Nat) (actual : Option Nat)
  /-- Typed decoder returned a typed codec failure. -/
  | codecFailed (failure : CodecFailure)
  deriving DecidableEq, Repr

/-- Profile read result pairing the neutral `Read` with its identifiable `ReadEvent`
-/
structure ObservedRead where
  /-- Underlying neutral read outcome. -/
  read : Read
  /-- Identifiable event for Rust mismatch and loss counters. -/
  event : ReadEvent
  deriving DecidableEq

/-- Typed read with identifiable mismatch vs absence events. Payload absence
is checked before encoding comparison so valid absent-payload frames (`payload = none`,
`encoding = none`) emit `.payloadAbsent` rather than `.encodingMismatch`. -/
def readFrameObserved (h : Handle) (m : Message) (typed : Bool) (decode : Decoder) :
    ObservedRead :=
  let base := readFrame h m typed decode
  if !h.route.accepts m then ⟨base, .routeRejected⟩
  else if !typed then ⟨base, .accepted⟩
  else if m.payload.isNone then ⟨base, .payloadAbsent⟩
  else if m.encoding != some h.route.encoding then
    ⟨base, .encodingMismatch h.route.encoding m.encoding⟩
  else match decode m.bytes with
    | .error f => ⟨base, .codecFailed f⟩
    | .ok _ => ⟨base, .accepted⟩

/-- Profile-level observed read consuming a verified `ProfileHandle` whose core route is
guaranteed to equal `effectiveRoute`. -/
def readFrameProfile (ph : ProfileHandle) (m : Message) (typed : Bool) (decode : Decoder) :
    ObservedRead :=
  readFrameObserved ph.core m typed decode

end UPProtocol.Profile.Transport.Routes
