import UPProtocol.Spec.Profile.Wires.Sender
import UPProtocol.Thm.Wires.Profile

/-!
# Profile role-bound E2E sender proofs

Proves, and: role-bound construction rejects
incoherent sending tuples and invalid route keys by name before derivation, names the route in
every role failure, refuses response roles as sequence senders and unavailable initialization
readings, rejects mismatched supplied Data-IDs naming both values, and every emission uses the
header family of the originating role with the role-derived ID and the reserved counter.

## Main theorems

* `open_bound_coherent`, `open_bound_rejects_incoherent`, `open_bound_rejects_mismatch`,
  `open_bound_rejects_response`, `open_bound_rejects_missing_reading`.
* `bound_sender_matches_derived`, `send_serialized_family`, `send_serialized_preserves_binding`,
  `emit_native_postcondition`, `responder_server_id`.
-/

namespace UPProtocol.Profile.Wires.Sender

open UPProtocol.Wires
open UPProtocol.Wires.E2E

/-- Every constructed sender carries a coherent tuple on a valid sending
route key and originates frames. -/
theorem open_bound_coherent (role : SendingRole) (sid st en : Option Nat) (bs : BoundSender)
    (ok : openBoundSender role sid st en = .ok bs) :
    bs.role = role ∧ coherent role.key role.sender = true ∧ validRouteKey role.key = true ∧
      role.key.kind ≠ .response := by
  have hr : bs.role = role := by
    revert ok
    unfold openBoundSender
    split
    · simp
    split
    · simp
    split
    · simp
    split
    · simp
    split
    · simp
    split
    · simp
    split
    · split
      · simp
      · split
        · intro h; cases h; rfl
        · simp
    · simp
  subst hr
  exact ⟨rfl, bs.tupleCoherent, bs.routeValid, bs.originates⟩

/-- An incoherent tuple (for example a Publish source resource `0x8000` on
route `0x8001`) is refused by name, naming the route, before any derivation. -/
theorem open_bound_rejects_incoherent (role : SendingRole) (sid st en : Option Nat)
    (loc : String) (hLoc : role.key.locality ≠ .missing)
    (hCtx : context role.key.locality = some loc) (hKey : validRouteKey role.key = true)
    (hBad : coherent role.key role.sender = false) :
    openBoundSender role sid st en =
      .error (.invalidRole role.role role.key .incoherentResource) := by
  simp [openBoundSender, checkRole, hLoc, hCtx, hKey, hBad]

/-- Two routes refused for a missing locality give different failures. -/
theorem missing_locality_names_route (role : SendingRole) (sid st en : Option Nat)
    (hLoc : role.key.locality = .missing) :
    openBoundSender role sid st en =
      .error (.invalidRole role.role role.key .missingLocality) := by
  simp [openBoundSender, checkRole, hLoc]

/-- A response role constructs no sequence sender: servers echo the request. -/
theorem open_bound_rejects_response (role : SendingRole) (sid st en : Option Nat)
    (hCheck : checkRole role = .ok ()) (hResp : role.key.kind = .response) :
    openBoundSender role sid st en = .error (.echoRole role.role role.key) := by
  simp [openBoundSender, hCheck, hResp]

/-- An unavailable initialization reading yields no sender. -/
theorem open_bound_rejects_missing_reading (role : SendingRole) (sid en : Option Nat) :
    (openBoundSender role sid none en).toOption = none := by
  unfold openBoundSender
  split
  · rfl
  split
  · rfl
  split
  · rfl
  split
  · rfl
  split
  · rfl
  split
  · rfl
  · rfl

/-- Supplying a Data-ID that disagrees with the role-derived ID is refused with both
expected and supplied IDs named. -/
theorem open_bound_rejects_mismatch (role : SendingRole) (expected supplied : Nat)
    (st en : Option Nat) (hCheck : checkRole role = .ok ())
    (hResp : role.key.kind ≠ .response) (hKey : validRouteKey role.key = true)
    (hCoh : coherent role.key role.sender = true)
    (hDer : deriveID role.key role.sender = some expected) (hNe : supplied ≠ expected) :
    openBoundSender role (some supplied) st en =
      .error (.idMismatch role.role expected supplied) := by
  unfold openBoundSender
  simp only [hCheck, hResp, hKey, hCoh, dite_false, Bool.true_eq_false]
  split
  · rename_i hNone; rw [hDer] at hNone; contradiction
  · rename_i exp' hExp
    rw [hDer] at hExp; cases hExp
    simp [hNe]

/-- Every constructed `BoundSender` carries a sender whose Data-ID equals its role-derived
ID. -/
theorem bound_sender_matches_derived (bs : BoundSender) :
    deriveID bs.role.key bs.role.sender = some bs.sender.dataID.toNat := by
  rw [bs.idBound]
  exact bs.derivedProof

/-- A serialized emission succeeds only with the originating role's header family:
a Publish role can never emit a request header. -/
theorem send_serialized_family {α : Type} (d : Serialized.Composition α) (bs : BoundSender)
    (v : α) (available : Bool) (f : Bytes)
    (ok : (sendSerializedBound d bs v available).2 = .ok f) : d.kind = family bs.role.key := by
  unfold sendSerializedBound at ok
  split at ok
  · simp at ok
  · rename_i h; exact Classical.not_not.mp h

/-- Emitting a protected serialized frame through `sendSerializedBound` preserves the
role, the role-derived Data-ID binding and the coherence evidence. -/
theorem send_serialized_preserves_binding {α : Type} (d : Serialized.Composition α)
    (bs : BoundSender) (v : α) (available : Bool) :
    let next := (sendSerializedBound d bs v available).1
    next.role = bs.role ∧ deriveID next.role.key next.role.sender =
      some next.sender.dataID.toNat := by
  refine ⟨?_, bound_sender_matches_derived _⟩
  unfold sendSerializedBound
  split
  · rfl
  · dsimp only
    split <;> rfl

/-- Postcondition of a native emission: the emitted bytes are exactly the native
encoding under the originating role's header family (`rpc` iff the role is a Request), for an
origin carrying the role-derived Data-ID and the counter reserved from the sender's previous
state. -/
theorem emit_native_postcondition (a : Native.Agreement) (bs : BoundSender) (body f : Bytes)
    (ok : (emitNativeBound a bs body).2 = .ok f) :
    ∃ locked, reserve bs.sender = .ok locked ∧ locked.next = bs.sender.next + 1 ∧
      locked.dataID = bs.sender.dataID ∧
      (Native.emitValue a locked (family bs.role.key == .request) body).2 = .ok f := by
  unfold emitNativeBound at ok
  split at ok
  · simp at ok
  · rename_i locked hr
    have hr0 := hr
    have adv : locked.next = bs.sender.next + 1 ∧ locked.dataID = bs.sender.dataID := by
      unfold reserve at hr
      split at hr
      · simp at hr
      split at hr
      · simp at hr
      · cases hr; exact ⟨rfl, rfl⟩
    refine ⟨locked, hr0, adv.1, adv.2, ?_⟩
    split at ok
    split at ok
    all_goals simp_all

/-- A responder's reply always carries its role-derived server ID. -/
theorem responder_server_id {α : Type} (d : Serialized.Composition α) (r : BoundResponder)
    (reply : Reply) (input : Serialized.Body α) (available : Bool) :
    replySerializedBound d r reply input available =
      Serialized.emitReply d {reply with server := r.derivedID} input available := rfl

end UPProtocol.Profile.Wires.Sender
