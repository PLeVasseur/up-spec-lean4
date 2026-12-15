import UPProtocol.Spec.Profile.Wires.Sender
import UPProtocol.Thm.Wires.Profile
import UPProtocol.Thm.Wires.Serialized
import UPProtocol.Spec.Wires.Lease

/-!
# Profile role-bound E2E sender proofs

Role-bound construction rejects
incoherent sending tuples and invalid route keys by name before derivation, names the route on
locality failures, refuses response roles as sequence senders and unavailable initialization
readings, rejects mismatched supplied Data-IDs naming both values, and every emission uses the
header family of the originating role with the role-derived ID and the reserved counter.

## Main theorems

* `open_bound_coherent`, `open_bound_rejects_incoherent`, `open_bound_rejects_mismatch`,
  `open_bound_rejects_response`, `open_bound_rejects_missing_reading`.
* `bound_sender_matches_derived`, `send_serialized_family`, `send_serialized_preserves_binding`,
  `emit_native_postcondition`, `responder_server_id`.
* `tag_origin`, `no_retarget`, `prewire_no_tag`, `wrong_encoding_no_tag`,
  `serialized_echoes_request`, `native_echoes_request`.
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

/-- A missing locality refusal carries the exact role and route. -/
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

/-- The responder determines the server ID. -/
theorem responder_server_id (r : BoundResponder) (tag : RequestTag r) (row : ReplyRow) :
    (boundReply r tag row).server = r.derivedID := rfl

/-- Four independent byte-level projections of a response. -/
def EchoesRequest (r : BoundResponder) (tag : RequestTag r) (bs : Bytes) : Prop :=
  field bs 0 4 = r.derivedID ∧ field bs 24 4 = field tag.val 0 4 ∧
  field bs 8 6 = (stamp tag.val).counter ∧ field bs 14 10 = (stamp tag.val).incarnation

private theorem read_field_at (pre tail : Bytes) (w v n : Nat) (len : pre.length = n)
    (fits : v < 256 ^ w) : field (pre ++ (writeBE w v ++ tail)) n w = v := by
  unfold field
  rw [← len, List.drop_left, List.take_left' (length_write_be w v), read_write_be _ _ fits]

private theorem reply_fields (r : BoundResponder) (tag : RequestTag r) (row : ReplyRow)
    (n : Nat) (front tail : Bytes) (ok : replyHeader (boundReply r tag row) n = .ok front) :
    EchoesRequest r tag (front ++ tail) := by
  unfold replyHeader at ok
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals try contradiction
  cases ok
  unfold EchoesRequest
  simp only [boundReply]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [List.append_assoc]
    exact read_field_at [] _ _ _ _ rfl r.bounded
  · rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc]
    rw [List.append_assoc]
    apply read_field_at
    · simp
    · exact field_bound _ _ _
  · rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc,
      List.append_assoc, List.append_assoc]
    rw [List.append_assoc]
    apply read_field_at
    · simp
    · exact field_bound _ _ _
  · rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc,
      List.append_assoc]
    rw [List.append_assoc]
    apply read_field_at
    · simp
    · exact field_bound _ _ _

/-- Every successful serialized emission echoes the checked request on the actual bytes. -/
theorem serialized_echoes_request {α : Type} (d : Serialized.Composition α) (r : BoundResponder)
    (tag : RequestTag r) (row : ReplyRow) (input : Serialized.Body α) (available : Bool)
    (bs : Bytes) (ok : replySerializedBound d r tag row input available = .ok bs) :
    EchoesRequest r tag bs := by
  obtain ⟨front, body, h, rfl, _⟩ :=
      Serialized.emit_reply_fits_reservation d _ input available bs ok
  rw [List.append_assoc]
  exact reply_fields r tag row _ front _ h

/-- Every successful native emission, including a header-only row, carries the same echoes. -/
theorem native_echoes_request (a : Native.Agreement) (r : BoundResponder) (tag : RequestTag r)
    (row : ReplyRow) (input : Option Bytes) (bs : Bytes)
    (ok : replyNativeBound a r tag row input = .ok bs) : EchoesRequest r tag bs := by
  unfold replyNativeBound Native.emitReply at ok
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals try contradiction
  all_goals
    cases ok
    rw [List.append_assoc]
    apply reply_fields
    assumption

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

/-- A bound response supplies the exact producer witness for the prepared native route. -/
theorem bound_reply_producer (pr : Native.PreparedRoute) (r : BoundResponder)
    (tag : RequestTag r) (row : ReplyRow) (body : Option Bytes) (bs : Bytes)
    (method : pr.headerLen = 48)
    (ok : replyNativeBound pr.agreement r tag row body = .ok bs) :
    Native.ProducerWitness pr bs (if body.isSome then .value else .headerOnly) :=
  .reply (boundReply r tag row) body bs method ok

/-- Both the setup-checked service bytes and the exact screened observation are necessary. -/
theorem tag_origin (r : BoundResponder) (tag : RequestTag r) :
    (∃ bs, invokedService tag.table.table.plan.key = some bs ∧
      tuple r.role.key r.role.sender = some bs) ∧
    screenRequest tag.table tag.input = some (tag.val, tag.required) := by
  have route := tag.checked.1
  simp only [corresponding, Bool.and_eq_true, Option.any_eq_true, decide_eq_true_eq] at route
  exact ⟨route.2, tag.checked.2⟩

/-- Equal method numbers cannot transport a checked request to another canonical service. -/
theorem no_retarget {r s : BoundResponder} (tag : RequestTag r)
    (different : tuple r.role.key r.role.sender ≠ tuple s.role.key s.role.sender) :
    ¬ CheckedRequest s tag.table tag.input tag.val tag.required := by
  intro h
  obtain ⟨b, hb, hr⟩ := (tag_origin r tag).1
  have route := h.1
  simp [corresponding, hb] at route
  exact different (hr.trans route.2.symm)

/-- No bytes, including a payload also used by a successful frame, can certify this
native request if the profile stopped before the wire. -/
theorem prewire_no_tag (r : BoundResponder) (t : Rpc.RustTable) (ctx : Native.ProfileContext)
    (a : Native.Agreement) (f : Native.Frame) (op : Unit → Bool) (copy : Native.CopyObservation)
    (stop : (Native.transition ctx (.ingress t) a f none op none none
      copy).report.probes.wireInvocations = 0) :
    checkRequest r t (.native ctx a f op copy) = none ∧
      ∀ bs row, ¬ CheckedRequest r t (.native ctx a f op copy) bs row := by
  have denied : screenRequest t (.native ctx a f op copy) = none := by
    simp [screenRequest, stop, guard]
  constructor
  · unfold checkRequest
    split
    · split <;> simp_all
    · rfl
  · simp [CheckedRequest, denied]

/-- A wrong encoding is silent even when the lower-level wire could parse the same bytes. -/
theorem wrong_encoding_no_tag (r : BoundResponder) (t : Rpc.RustTable)
    (ctx : Native.ProfileContext) (a : Native.Agreement) (f : Native.Frame)
    (op : Unit → Bool) (copy : Native.CopyObservation) (wrong : f.packet.encoding ≠ a.encoding) :
    checkRequest r t (.native ctx a f op copy) = none := by
  apply (prewire_no_tag r t ctx a f op copy ?_).1
  cases hm : member t.table.plan f.packet.sender <;> cases ht : op () <;>
    cases he : f.packet.present <;>
      simp [Native.transition, Rpc.screen, hm, ht, Native.encodingExit, he, wrong,
        Native.profileReject]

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
  .native ctx wire f (fun _ => true) .stable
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
    neither r t (.native ctx wire f (fun _ => false) .stable) &&
    neither r t (nativeInput {f with writer := none}) &&
    neither r t (.native ctx cp f (fun _ => true) .unstable) &&
    both r t (.native ctx cp f (fun _ => true) .stable) f.packet.bytes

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

end UPProtocol.Profile.Wires.Sender
