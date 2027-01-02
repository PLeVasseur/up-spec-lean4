-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Thm.Profile.Transport.Iceoryx2

/-!
# Executable ground tests and concrete regressions for `UPProtocol.Thm.Profile.Transport.Iceoryx2`

Relocated from `UPProtocol.Thm.Profile.Transport.Iceoryx2` so `UPProtocol/Thm/` holds strictly symbolic parameterized theorems.
-/

namespace UPProtocol

namespace Profile

namespace Transport

namespace Iceoryx2
open UPProtocol.Transport
open UPProtocol.Transport.Iceoryx2
open UPProtocol.Profile.Transport.Metadata
open UPProtocol.Profile.Transport.Routes
open UPProtocol.Profile.Transport.Iceoryx2

/-- Pre-exposure `linkDown` submission (P01 / C2): `publishTransmit` preserves
`.unavailable`, `exposed = false`, untouched frame bytes (never wiped after submission),
and the successor pool with the slot returned once and immediately re-grantable. -/
theorem publish_linkDown_returns_slot_without_wipe :
    let src : Uri := ⟨"ecu1", 0x100, 1, 1, 0x8001⟩
    let rt : Route :=
      { number := 11, source := src, storage := .zeroCopy, wire := .serialized,
        encoding := 1, maxBytes := 32, alignment := 8, slots := 1, depth := 2,
        receivers := [1], fixed := true, zeroLength := true }
    let cp : Capability :=
      { storage := .zeroCopy, maxBytes := 64, alignment := 16, slots := 2,
        zeroLength := true, backingBytes := 1024 }
    let lim : Limits := { order := .littleEndian, alignment := 8, metadata := 16, payload := 32 }
    let id : Id := ⟨0x03E87000, 0x8000000000000001⟩
    let msg : Message :=
      { id := id, source := src, kind := .publish, encoding := some 1, payload := some [9, 8] }
    let dec : Metadata.Decoded :=
      { format := 0, attributes := { msg with payload := none }, present := some true }
    let codec : MetadataDecoder := fun bs => if bs == [1, 2, 3, 4] then some dec else none
    (match admitProfileRoute .sendOnly rt cp with
     | none => false
     | some ph =>
       match ZeroCopy.initial ph.core with
       | none => false
       | some p0 =>
         match grantTransmit ph codec p0 lim 64 128 4 2 msg with
         | .error _ => false
         | .ok st0 =>
           match writeTransmit st0 dec [1, 2, 3, 4] [9, 8] none with
           | none => false
           | some st1 =>
             match publishTransmit st1 .linkDown with
             | .error _ => false
             | .ok out =>
               out.code == .unavailable &&
               out.exposed == false &&
               out.state.phase == .submitFailed .unavailable false &&
               out.state.region == st1.region &&
               out.state.pool.returns == st1.pool.returns + 1 &&
               (returnUnsent out.state).isNone &&
               (ZeroCopy.grant ph.core out.state.pool 2 msg).isOk) = true := by
  decide +kernel

/-- Post-exposure `ackLost` submission (P01 / C2): `publishTransmit` preserves `.unknown`,
`exposed = true`, untouched frame bytes, and the successor pool pinning the slot until
the receiver dequeues, drops, and completes physical return (`grant` returns
`.resourceExhausted` throughout queued, held, and pending-return phases, and succeeds only
after physical completion). -/
theorem publish_ackLost_withholds_until_drained :
    let src : Uri := ⟨"ecu1", 0x100, 1, 1, 0x8001⟩
    let rt : Route :=
      { number := 11, source := src, storage := .zeroCopy, wire := .serialized,
        encoding := 1, maxBytes := 32, alignment := 8, slots := 1, depth := 2,
        receivers := [1], fixed := true, zeroLength := true }
    let cp : Capability :=
      { storage := .zeroCopy, maxBytes := 64, alignment := 16, slots := 2,
        zeroLength := true, backingBytes := 1024 }
    let lim : Limits := { order := .littleEndian, alignment := 8, metadata := 16, payload := 32 }
    let id : Id := ⟨0x03E87000, 0x8000000000000001⟩
    let msg : Message :=
      { id := id, source := src, kind := .publish, encoding := some 1, payload := some [9, 8] }
    let dec : Metadata.Decoded :=
      { format := 0, attributes := { msg with payload := none }, present := some true }
    let codec : MetadataDecoder := fun bs => if bs == [1, 2, 3, 4] then some dec else none
    (match admitProfileRoute .sendOnly rt cp with
     | none => false
     | some ph =>
       let h := ph.core
       let isExhausted (p : MappedPool) : Bool :=
         match ZeroCopy.grant h p 2 msg with
         | .error .resourceExhausted => true
         | _ => false
       match ZeroCopy.initial h with
       | none => false
       | some p0 =>
         match grantTransmit ph codec p0 lim 64 128 4 2 msg with
         | .error _ => false
         | .ok st0 =>
           match writeTransmit st0 dec [1, 2, 3, 4] [9, 8] none with
           | none => false
           | some st1 =>
             match publishTransmit st1 .ackLost with
             | .error _ => false
             | .ok out =>
               let p1 := out.state.pool
               let k := st1.grantKey
               let tk : Ticket := ⟨k, 1⟩
               let blockedQueued := isExhausted p1
               let p2 := ZeroCopy.advance h p1 (.receive 1 false .normal)
               let blockedHeld := isExhausted p2
               let p3 := ZeroCopy.advance h p2 (.drop tk)
               let blockedPending := isExhausted p3
               let p4 := ZeroCopy.advance h p3 (.complete tk)
               let regrantedAfterComplete := (ZeroCopy.grant h p4 2 msg).isOk
               out.code == .unknown &&
               out.exposed == true &&
               out.state.phase == .submitFailed .unknown true &&
               out.state.region == st1.region &&
               (returnUnsent out.state).isNone &&
               blockedQueued && blockedHeld && blockedPending &&
               p4.returns == st1.pool.returns + 1 && regrantedAfterComplete) = true := by
  decide +kernel

/-- Concrete E03 closure: a record declaring token `"abc"` with a 1-byte zero metadata
slice and empty span `(1, 0)` is rejected by `writeTransmit`, whereas a codec-indexed
`MetadataEncodingWitness` carrying the genuine prefixed bytes `[0, 0x61, 0x62, 0x63]` with
token span `(1, 3)` is accepted by `writeTransmitWithWitness`. -/
theorem e03_forged_token_rejected_witness_accepted :
    let badRejected : Bool :=
      match ZeroCopy.initial e03SendHandle.core with
      | none => false
      | some p0 =>
        match grantTransmit e03SendHandle e03PrefixedDecoder p0 e03Limits 64 128 1 2
            e03RequestMsg with
        | .error _ => false
        | .ok st0 => (writeTransmit st0 e03Decoded [0] [9, 8] (some (1, 0))).isNone
    let goodAccepted : Bool :=
      match ZeroCopy.initial e03SendHandle.core with
      | none => false
      | some p0 =>
        match grantTransmit e03SendHandle e03PrefixedDecoder p0 e03Limits 64 128 4 2
            e03RequestMsg with
        | .error _ => false
        | .ok st0 =>
          (writeTransmitWithWitness st0 e03PrefixedWitness [9, 8]).isSome
    badRejected = true ∧ goodAccepted = true := by
  decide +kernel

/-- R03 regressions on the E03 route:
1. A receive-only handle is refused at `grantTransmit` with `.failedPrecondition`.
2. A send-only handle with `senderMin = some 8` refuses a 2-byte payload `[9, 8]` even with
   valid prefixed metadata.
3. Under `e03PrefixedDecoder` (requiring `[0, 97, 98, 99]`), unprefixed `[97, 98, 99]` is
   refused at `writeTransmit` even though the token span `(0, 3)` matches `"abc"`.
4. With valid prefixed metadata `[0, 97, 98, 99]` via `e03PrefixedWitness`, write, publish,
   and physical self-admission succeed. A different decoder refuses the emitted frame. -/
theorem e03_r03_direction_floor_and_codec_regressions :
    let recvRejected : Bool :=
      match e03CheckedHandle .receive with
      | none => false
      | some ph =>
        match ZeroCopy.initial ph.core with
        | none => false
        | some p0 =>
          match grantTransmit ph e03PrefixedDecoder p0 e03Limits 64 128 4 2 e03RequestMsg with
          | .error .failedPrecondition => true
          | _ => false
    let floor8Rejected : Bool :=
      match e03CheckedHandle .sendOnly (some 8) with
      | none => false
      | some ph =>
        match ZeroCopy.initial ph.core with
        | none => false
        | some p0 =>
          match grantTransmit ph e03PrefixedDecoder p0 e03Limits 64 128 4 2 e03RequestMsg with
          | .error _ => false
          | .ok st0 =>
            (writeTransmit st0 e03Decoded [0, 0x61, 0x62, 0x63] [9, 8] (some (1, 3))).isNone
    let badPrefixRejected : Bool :=
      match ZeroCopy.initial e03SendHandle.core with
      | none => false
      | some p0 =>
        match grantTransmit e03SendHandle e03PrefixedDecoder p0 e03Limits 64 128 3 2
            e03RequestMsg with
        | .error _ => false
        | .ok st0 =>
          (writeTransmit st0 e03Decoded [0x61, 0x62, 0x63] [9, 8] (some (0, 3))).isNone
    let goodPublishAndSelfAdmit : Bool :=
      let ch := e03CheckedChannel
      match ZeroCopy.initial ch.handle with
      | none => false
      | some p0 =>
        match ch.grantTransmit p0 64 128 4 2 e03RequestMsg with
        | .error _ => false
        | .ok st0 =>
          match ch.writeTransmitWithWitness st0 e03PrefixedWitness [9, 8] with
          | none => false
          | some st1 =>
            match ch.publishTransmit st1 with
            | .error _ => false
            | .ok out =>
              let wrongCodec : MetadataDecoder :=
                fun bs => if bs == [1, 0x61, 0x62, 0x63] then some e03Decoded else none
              let recvOk : Bool :=
                match selfAdmission ch.limits ch.handle ch.decode out.frame with
                | .ok m => m == e03RequestMsg
                | .error _ => false
              let wrongRefused : Bool :=
                match selfAdmission ch.limits ch.handle wrongCodec out.frame with
                | .error (.element .decode) => true
                | _ => false
              out.code == .ok && recvOk && wrongRefused
    recvRejected = true ∧ floor8Rejected = true ∧
    badPrefixRejected = true ∧ goodPublishAndSelfAdmit = true := by
  decide +kernel

/-- Concrete P04 closure: supplying `alignment = 1` to physical `selfAdmission` on a handle
declaring `alignment = 8` with payload address `65` is rejected with
`.error (.binding .alignment)`. -/
theorem p04_mismatched_alignment_refused :
    let src : Uri := ⟨"ecu1", 0x100, 1, 1, 0x8001⟩
    let rt : Route :=
      { number := 12, source := src, storage := .zeroCopy, wire := .serialized,
        encoding := 1, maxBytes := 32, alignment := 8, zeroLength := true }
    let cp : Capability :=
      { storage := .zeroCopy, maxBytes := 64, alignment := 16, zeroLength := true,
        backingBytes := 1024 }
    let h : Handle := ⟨rt, cp, by decide⟩
    let badLim : Limits := { order := .littleEndian, alignment := 1, metadata := 16, payload := 32 }
    let id : Id := ⟨0x03E87000, 0x8000000000000001⟩
    let msg : Message := { id := id, source := src, kind := .publish, encoding := some 1 }
    let dec : Metadata.Decoded := { format := 0, attributes := msg, present := some true }
    let hdr : Bytes := Iceoryx2.header .littleEndian ⟨1, 1, 2, 1⟩
    let frm : Frame := { headerBase := 8, headerBytes := hdr, base := 64, region := [1, 9, 8] }
    selfAdmission badLim h (fun _ => some dec) frm = .error (.binding .alignment) := by
  exact receive_rejects_mismatched_alignment _ _ _ _ (by decide)

private def denyPull (methods : List Delivery) (code : UCode) : Bool :=
  (admitProfileRoute .receive { e03Route with delivery := .retained }
    { e03Cap with methods }).any fun ph =>
    (BoundChannel.bind ph e03Limits e03PrefixedDecoder).toOption.any fun ch =>
      match ch.receive ⟨0, [], 0, []⟩ with
      | .error (.entry actual) => actual == code
      | _ => false

#guard denyPull [.retained] .unimplemented

#guard denyPull [.pull, .retained] .failedPrecondition

#guard match e03CheckedChannel.receive ⟨0, [], 0, []⟩ with
  | .error (.entry .failedPrecondition) => true
  | _ => false

#guard
  let c := { e03Cap with zeroLength := false }
  let f : Frame := ⟨64, header .littleEndian ⟨4, 8, 0, 8⟩, 128, [0, 97, 98, 99, 0, 0, 0, 0]⟩
  (admitProfileRoute .receive e03Route c).isNone &&
    (admitProfileRoute .sendOnly e03Route c).isNone &&
    (admitProfileRoute .sendOnly e03Route c (some 8)).any fun ph =>
      (BoundChannel.bind ph e03Limits e03PrefixedDecoder).toOption.any fun ch =>
        (selfAdmission ch.limits ch.handle ch.decode f).isOk &&
          match ch.receive f with
          | .error (.entry .failedPrecondition) => true
          | _ => false

#guard
  let frame := fun offset n =>
    Frame.mk 64 (header .littleEndian ⟨1, offset, 0, 8⟩) 128 (List.replicate n 0)
  (physical e03Limits (frame 8 55)).isOk &&
    (match physical e03Limits (frame 8 56) with | .error .extent => true | _ => false) &&
    (match physical e03Limits (frame 7 8) with | .error .mappedAddress => true | _ => false)

private def setupOk (r : Limits) : Bool :=
  (BoundChannel.bind e03SendHandle r e03PrefixedDecoder).isOk

/-- E03 limits rebuilt at width `w` under declared unsigned displacements: coherent, with the
object ceiling at `w` and the alignment ceiling at `(w + 1) / 2`. The address-interval controls
use these so that a narrow width tests address arithmetic under a coherent
unsigned displacement limit. -/
private def unsignedAt (w : Nat) : Limits :=
  ({ e03Limits with signedDisplacements := false } : Limits).withAddressMax w

#guard
  let rt := { e03Route with wire := .native 7 32 8 }
  let cap := { e03Cap with layouts := [7] }
  (admitProfileRoute .sendOnly rt cap).any (fun ph =>
    (BoundChannel.bind ph e03Limits e03PrefixedDecoder).isOk) &&
  (admitProfileRoute .sendOnly { rt with alignment := 16 } cap).isNone

#guard
  let rt := { e03Route with wire := .native 7 32 8 }
  let cap := { e03Cap with layouts := [7] }
  let dec := { e03Decoded with wire := some rt.wire }
  let codec := fun _ : Bytes => some dec
  let bytes := List.replicate 32 7
  (admitProfileRoute .sendOnly rt cap).any fun ph =>
    (ZeroCopy.initial ph.core).any fun p =>
      (grantTransmit ph codec p e03Limits 64 128 4 32 e03RequestMsg).toOption.any fun g =>
        let write := fun s => writeTransmit s dec [0, 97, 98, 99] bytes (some (1, 3))
        (write g).any fun t =>
          (write { g with pool := t.pool }).isNone &&
            (publishTransmit t).toOption.any fun out => out.code == .ok

private def grantOk (r : Limits) (headerBase base : Nat) : Bool :=
  (ZeroCopy.initial e03SendHandle.core).any fun p =>
    (grantTransmit e03SendHandle e03PrefixedDecoder p r headerBase base 4 2 e03RequestMsg).isOk

/-- Exercise input, intermediate sums, object width, alignment and both address intervals.
The region spans addresses 128 through 182 even for a two-byte payload. -/
theorem geometry_controls :
    let wide := { e03Limits with signedDisplacements := false, objectMax := 2^64 - 1 }
    setupOk { e03Limits with metadata := 2^64 } = false ∧
    setupOk { wide with metadata := 2^64 - 32 } = false ∧
    setupOk { wide with metadata := 2^64 - 40 } = false ∧
    representable { wide with metadata := 2^64 - 40 } = false ∧
    representable { wide with metadata := 2^64 - 41 } = true ∧
    setupOk { wide with addressMax := 2^65 - 1, metadata := 2^64 - 40 } = false ∧
    setupOk { wide with addressMax := 2^65 - 1, metadata := 2^64 - 41 } = true ∧
    setupOk { wide with metadata := 2^64 - 41 } = false ∧
    setupOk { wide with metadata := 2^64 - 87 } = false ∧
    setupOk { wide with metadata := 2^64 - 88 } = true ∧
    setupOk { e03Limits with alignmentMax := 4 } = false ∧
    setupOk { e03Limits with objectMax := 54 } = false ∧
    grantOk { unsignedAt 183 with objectMax := 55 } 64 128 = true ∧
    grantOk (unsignedAt 159) 64 128 = false ∧
    grantOk (unsignedAt 182) 64 128 = false ∧
    grantOk (unsignedAt 199) 160 64 = false ∧
    grantOk (unsignedAt 200) 160 64 = true ∧
    setupOk { e03Limits with objectMax := 2^64 - 1 } = false ∧
    grantOk { e03Limits with addressMax := 200 } 160 64 = false := by
  decide +kernel

private def tamperChecks (ch : BoundChannel) (st : TransmitState ch.profile ch.decode) :
    Bool :=
  let refused := fun s => match ch.publishTransmit s with
    | .error .frameInvalid => true
    | _ => false
  st.frame.any fun f =>
    let badTail := st.region.set (st.regionLen - 1) 9
    refused { st with frame := some { f with headerBytes := [] } } &&
    refused { st with tokenSpan := some (0, 3) } &&
    refused { st with frame := some { f with base := f.base + 8 } } &&
    refused { st with frame := some { f with region := badTail } } &&
    (if eq : badTail.take st.metaLen = st.region.take st.metaLen then
      refused { st with
        region := badTail, frame := some { f with region := badTail }
        codecVerified := fun hc => by rw [eq]; exact st.codecVerified hc }
    else false) &&
    refused { st with recorded := some 1 } &&
    refused { st with
      grantKey := { st.grantKey with generation := st.grantKey.generation + 1 } } &&
    refused { st with currentPayloadLen := 2 } &&
    (ZeroCopy.edit ch.handle st.pool st.grantKey
      (.write ([7, 6] ++ List.replicate 30 0))).any fun p =>
        refused { st with pool := { st.pool with toPool := p } } &&
          (ZeroCopy.giveBack ch.handle p st.grantKey).isSome

private def channelChecks : Bool :=
  (e03CheckedHandle .bidirectional).any fun ph =>
    (ZeroCopy.initial ph.core).any fun p =>
      let r := e03Limits
      let bind := fun lim => (BoundChannel.bind ph lim e03PrefixedDecoder).toOption
      (bind r).any fun ch =>
        (ch.grantTransmit p 64 128 4 2 e03RequestMsg).toOption.any fun st =>
          (ch.writeTransmit st e03Decoded [0, 97, 98, 99] [9, 8] (some (1, 3))).any fun t =>
            let mismatch := fun lim =>
              if ok : checkLimitsForHandle lim ch.profile.core = none then
                let other : BoundChannel := ⟨ch.profile, lim, ch.decode, ok⟩
                (other.writeTransmit st e03Decoded [0, 97, 98, 99] [9, 8] (some (1, 3))).isNone &&
                  (other.returnUnsent t).isNone &&
                  match other.publishTransmit t with
                  | .error .routeMismatch => true
                  | _ => false
              else false
            mismatch { r with order := .bigEndian } && mismatch { r with metadata := 1 } &&
              tamperChecks ch t && (ch.publishTransmit t).toOption.any fun out =>
                out.code == .ok && (ch.receive out.frame).toOption == some e03RequestMsg

#guard channelChecks

private def variableGrant : Bool :=
  (admitProfileRoute .bidirectional { e03Route with fixed := false } e03Cap).any fun ph =>
    (ZeroCopy.initial ph.core).any fun p =>
      (BoundChannel.bind ph e03Limits e03PrefixedDecoder).toOption.any fun ch =>
        (ch.grantTransmit p 64 128 4 1 e03RequestMsg).toOption.any fun s =>
          let write := fun st bs =>
            ch.writeTransmit st e03Decoded [0, 97, 98, 99] bs (some (1, 3))
          let works := fun st size bs => (write st bs).any fun t =>
            t.requested == 1 && t.initialPayloadLen == 32 && t.currentPayloadLen == size &&
              t.recorded == some bs.length && (ch.publishTransmit t).toOption.any fun out =>
                out.code == .ok &&
                (layout ch.limits.order out.frame.headerBytes).payload.toNat == bs.length &&
                (ch.receive out.frame).toOption == some { e03RequestMsg with payload := some bs }
          works s 32 [9, 8] && works s 32 [1, 2, 3] && works s 32 (List.replicate 32 7) &&
            (write s (List.replicate 33 0)).isNone && (ch.shortenTransmit s 4).any fun cut =>
              (ch.shortenTransmit cut 5).isNone && (write cut [1, 2, 3, 4, 5]).isNone &&
                works cut 4 [9, 8]

#guard variableGrant

-- The same cut fits before and after a two-byte write, but only the grant may shrink.
private def shortenBeforeWrite : Bool :=
  (admitProfileRoute .bidirectional { e03Route with fixed := false } e03Cap).any fun ph =>
    (ZeroCopy.initial ph.core).any fun p =>
      (BoundChannel.bind ph e03Limits e03PrefixedDecoder).toOption.any fun ch =>
        (ch.grantTransmit p 64 128 4 1 e03RequestMsg).toOption.any fun g =>
          (ch.shortenTransmit g 4).any fun cut =>
            cut.currentPayloadLen == 4 &&
              (ch.writeTransmit g e03Decoded [0, 97, 98, 99] [9, 8] (some (1, 3))).any fun t =>
                t.phase == .initialized && t.currentPayloadLen == 32 && t.recorded == some 2 &&
                  (ch.shortenTransmit t 4).isNone

example : shortenBeforeWrite = true := by decide

-- Move the same grant to a receive-only handle with matching geometry and writer custody.
-- A successful sender cut and an eligible writer isolate the missing permission.
private def receiveOnlyCutRefused : Bool :=
  let route := { e03Route with fixed := false }
  (admitProfileRoute .bidirectional route e03Cap).any fun tx =>
    (admitProfileRoute .receive route e03Cap).any fun rx =>
      (ZeroCopy.initial tx.core).any fun p =>
        (grantTransmit tx e03PrefixedDecoder p e03Limits 64 128 4 1 e03RequestMsg).toOption.any
          fun g =>
            let s : TransmitState rx e03PrefixedDecoder :=
              { g with phase := .granted, codecVerified := fun h => by cases h }
            !rx.direction.hasSender && (shortenTransmit g 4).isSome &&
              (ZeroCopy.lookup rx.core s.pool.toPool s.grantKey).any fun
                | .writer w => grantMatches s w && (shortenTransmit s 4).isNone
                | _ => false

example : receiveOnlyCutRefused = true := by decide

private def fixedZero (present : Bool) (requested : Nat) : Bool :=
  let attrs := { e03RequestMsg with payload := none, encoding := if present then some 1 else none }
  let d := { e03Decoded with attributes := attrs, present := some present }
  let codec := fun _ : Bytes => some d
  (ZeroCopy.initial e03SendHandle.core).any fun p =>
    (grantTransmit e03SendHandle codec p e03Limits 64 128 4 requested attrs).toOption.any fun s =>
      (writeTransmit s d [0, 97, 98, 99] [] (some (1, 3))).any fun t =>
        t.currentPayloadLen == 32 && t.recorded == (if present then some 0 else none) &&
          (publishTransmit t).toOption.any fun out =>
            out.code == .ok && (layout e03Limits.order out.frame.headerBytes).payload == 0

#guard fixedZero false 0 && !fixedZero false 2

#guard fixedZero true 0 && !fixedZero true 2

-- The 32 → 4 → 3 trace inhabits both constructors, including a repeated cut.
private def twoCuts : Bool :=
  (admitProfileRoute .bidirectional { e03Route with fixed := false } e03Cap).any fun ph =>
    (ZeroCopy.initial ph.core).any fun p =>
      (grantTransmit ph e03PrefixedDecoder p e03Limits 64 128 4 1 e03RequestMsg).toOption.any
        fun g => (shortenTransmit g 4).any fun t => (shortenTransmit t 3).any fun u =>
          u.initialPayloadLen == 32 && u.currentPayloadLen == 3

example : ∃ (ph : ProfileHandle) (st : TransmitState ph e03PrefixedDecoder),
    ReachableGrant st ∧ st.initialPayloadLen = 32 ∧ st.currentPayloadLen = 3 := by
  have trace : twoCuts = true := by decide
  simp only [twoCuts, Option.any_eq_true, Bool.and_eq_true, beq_iff_eq] at trace
  obtain ⟨ph, _, p, _, g, allocated, t, first, u, second, sizes⟩ := trace
  cases run : grantTransmit ph e03PrefixedDecoder p e03Limits 64 128 4 1 e03RequestMsg with
  | error _ => simp [run, Except.toOption] at allocated
  | ok s =>
    simp only [run, Except.toOption, Option.some.injEq] at allocated
    subst s
    exact ⟨ph, u, .shorten (.shorten (.grant run) first) second, sizes⟩

-- Null-base & strict one-past-MAX top-of-address-space guard: null `headerBase`/`base` and
-- one-past overflow (`base + len = 255 > 254` or `headerBase + 40 = 2^64 > 2^64 - 1`) are
-- rejected by `mapped`/`grantTransmit`, while `base + len = 255 ≤ 255` passes.
#guard
  !mapped e03Limits 0 40 55 && !mapped e03Limits 64 0 55 &&
    !mapped e03Limits (drainEpochMax - 39) 64 55 &&
    mapped e03Limits (drainEpochMax - 47) 64 55 &&
    !grantOk e03Limits 0 40 && !grantOk e03Limits 64 0 &&
    let lim254 := { unsignedAt 254 with objectMax := 55 }
    let lim255 := { unsignedAt 255 with objectMax := 55 }
    !grantOk lim254 8 200 &&
    (ZeroCopy.initial e03SendHandle.core).any fun p =>
      match grantTransmit e03SendHandle e03PrefixedDecoder p lim255 8 200 4 2 e03RequestMsg with
      | .ok g =>
        match writeTransmitWithWitness g e03PrefixedWitness [9, 8] with
        | some t =>
          match publishTransmit t with
          | .ok out =>
            (selfAdmission lim255 e03SendHandle.core e03PrefixedDecoder out.frame).isOk &&
              UPProtocol.Transport.Iceoryx2.Shared.sharedLayout (profileLimits lim255) out.frame []
          | .error _ => false
        | none => false
      | .error _ => false

private def initializedAt (hb base : Nat) :
    Option (TransmitState e03SendHandle e03PrefixedDecoder) := do
  let pool ← ZeroCopy.initial e03SendHandle.core
  let g ← (e03CheckedChannel.grantTransmit pool hb base 4 2 e03RequestMsg).toOption
  e03CheckedChannel.writeTransmitWithWitness g e03PrefixedWitness [9, 8]

private def custodyChecks : Bool :=
  (initializedAt 64 128).any fun s =>
    let h := e03SendHandle.core
    let ticket : Ticket := ⟨s.grantKey, 0⟩
    let conflict := fun (p : MappedPool) =>
      let mixed := { s with pool := p }
      !ZeroCopy.consistent h p && (e03CheckedChannel.returnUnsent mixed).isNone &&
        (e03CheckedChannel.grantTransmit p 64 128 4 2 e03RequestMsg).toOption.isNone &&
        [Signal.normal, .linkDown, .overrun, .ackLost].all fun ev =>
          match e03CheckedChannel.publishTransmit mixed ev with
          | .error .frameInvalid => true
          | _ => false
    let stale := { ticket with key := { ticket.key with generation := 0 } }
    let zero := { s.pool with cells := s.pool.cells.map fun c => { c with generation := 0 } }
    let zeroWriter := { s with pool := zero, grantKey := stale.key }
    let orphan := { s.pool with cells := s.pool.cells.set 1 ⟨1, .shared e03RequestMsg⟩ }
    (ZeroCopy.lookup h zero stale.key).isSome &&
    (e03CheckedChannel.publishTransmit zeroWriter).toOption.isNone &&
    conflict orphan &&
    conflict { s.pool with cells := s.pool.cells ++ [{}] } &&
    conflict { s.pool with port := { pending := [stale] } } &&
    (e03CheckedChannel.publishTransmit s).toOption.any fun ok =>
      let queued := ok.state.pool
      let held := ZeroCopy.step h queued (.receive 0 false .normal)
      let pending := ZeroCopy.step h held (.drop ticket)
      ok.code == .ok && queued.port.queued == [ticket] && held.port.held == [ticket] &&
        pending.port.pending == [ticket] && [queued, held, pending].all fun live =>
          ZeroCopy.consistent h live && conflict { s.pool with port := live.port } &&
            (e03CheckedChannel.grantTransmit live 192 256 4 2 e03RequestMsg).toOption.any fun g =>
              g.grantKey.index != ticket.key.index &&
                (e03CheckedChannel.writeTransmitWithWitness g e03PrefixedWitness [9, 8]).any
                  fun other =>
                    (e03CheckedChannel.publishTransmit other .linkDown).toOption.any fun out =>
                      out.code == .unavailable && !out.exposed &&
                        out.state.pool.port.tickets == [ticket] &&
                        (ZeroCopy.grant h out.state.pool 2 e03RequestMsg).toOption.any
                          fun (k, _) => k.index == g.grantKey.index

/-- Real queued, held and pending custody permits other slots to be granted.
Splicing the same ledger onto a saved writer blocks all four signals before submit. -/
theorem custody_controls : custodyChecks = true := by decide +kernel

private def adjacentRoundTrip (hb base : Nat) : Bool :=
  (initializedAt hb base).any fun s =>
    (e03CheckedChannel.publishTransmit s).toOption.any fun out =>
      out.code == .ok &&
        (selfAdmission s.limits e03SendHandle.core e03PrefixedDecoder out.frame).isOk

private def aliasDenied (hb base : Nat) : Bool :=
  !grantOk e03Limits hb base && (initializedAt 8 base).any fun s =>
    s.frame.any fun f =>
      let alias := { f with headerBase := hb }
      let mixed := { s with headerBase := hb, frame := some alias }
      (Iceoryx2.check (profileLimits e03Limits) alias).isNone &&
        !(physical e03Limits alias).isOk &&
        match e03CheckedChannel.publishTransmit mixed with
        | .error .frameInvalid => true
        | _ => false

/-- E03 needs 40 + 55 non-null aligned addresses. Null bases (`headerBase = 0`), identical bases,
and one shared byte on either side fail at grant, public preflight and ingress. Both adjacent
orders still round-trip. -/
theorem disjoint_controls :
    setupOk (unsignedAt 63) = false ∧
    setupOk (unsignedAt 94) = false ∧
    setupOk (unsignedAt 95) = false ∧
    setupOk (unsignedAt 96) = true ∧
    grantOk (unsignedAt 95) 0 40 = false ∧
    grantOk (unsignedAt 96) 56 1 ∧
    grantOk (unsignedAt 103) 8 48 ∧
    setupOk { e03Limits with addressMax := 96 } = false ∧
    aliasDenied 128 128 ∧ aliasDenied 128 167 ∧ aliasDenied 128 74 ∧
    adjacentRoundTrip 128 168 ∧ adjacentRoundTrip 128 73 := by
  decide +kernel

-- `unsignedAt 95` refused at `bind` (`.extent`); `unsignedAt 96` binds and grants at `(56, 1)`.
#guard
  (match BoundChannel.bind e03SendHandle (unsignedAt 95) e03PrefixedDecoder with
    | .error .extent => true | _ => false) &&
  (match BoundChannel.bind e03SendHandle (unsignedAt 96) e03PrefixedDecoder with
    | .ok ch => (ZeroCopy.initial ch.handle).any fun p =>
        (ch.grantTransmit p 56 1 16 32 e03RequestMsg).isOk
    | .error _ => false)

/-! ### Checked `ShmSample` projection (`profileLimits`) and canonical `SourceAccess` receive -/

private def saServer : UPProtocol.Wires.E2E.RawSource := ⟨"srv", 1, 1, 1, 1⟩
private def saReplyKey : UPProtocol.Wires.E2E.RouteKey := ⟨.response, 1, none, .explicitNone⟩
private def saReplyPlan : UPProtocol.Wires.E2E.Plan :=
  ⟨saReplyKey, [⟨"svc", saServer, saReplyKey, .unconfigured⟩], .unconfigured⟩
private def saCall : UPProtocol.Wires.Rpc.Client :=
  { tenure := ⟨1, 9, 1⟩, plan := saReplyPlan, clientID := 42, sent := ⟨0, 10⟩, deadline := 100 }
private def saEmptyId : UPProtocol.Wires.Native.Identity := ⟨"empty", 0, 16, .empty, "abi", true⟩
private def saAgr : UPProtocol.Wires.Native.Agreement :=
  ⟨"demo", saEmptyId, saEmptyId, 0xf0e2, some ⟨saEmptyId, 0xf0e2, [], "e2e-native-v1"⟩,
   1, ⟨some 0xf0e2, []⟩, .copy 1024 48 true true, none, none⟩
private def saToU8 (bs : UPProtocol.Wires.Bytes) : Bytes :=
  bs.map fun b => UInt8.ofNat b.toNat
private def saServerId : Nat :=
  (UPProtocol.Wires.E2E.deriveID saReplyPlan.key saServer).getD 0
private def saValueReply : Bytes :=
  saToU8 ((UPProtocol.Wires.Native.emitReply saAgr
    ⟨saServerId, 42, saCall.sent, 0, .ok, 0⟩ (some [])).toOption.getD [])
private def saFailedReply : Bytes :=
  saToU8 ((UPProtocol.Wires.Native.emitReply saAgr
    ⟨saServerId, 42, saCall.sent, 1, .notFound, 0⟩ none).toOption.getD [])
private def saLim : Limits := { metadata := 8, payload := 48, alignment := 8 }
private def saSample (bs : Bytes) : ShmSample :=
  ⟨⟨64, UPProtocol.Transport.Iceoryx2.header .littleEndian ⟨8, 8, UInt64.ofNat bs.length, 8⟩,
      128, List.replicate 8 0 ++ bs⟩, bs.length, bs.length, 8, 3, .sourceAccess, true⟩
private def saGoodWriter : Option UPProtocol.Wires.Native.Writer := some ⟨saEmptyId, 1, none⟩
private def saReplyMode : UPProtocol.Wires.Native.Mode := .reply saCall saCall.tenure

private def saPublisher : UPProtocol.Wires.E2E.RawSource := ⟨"a", 1, 1, 1, 32769⟩
private def saTopicKey : UPProtocol.Wires.E2E.RouteKey := ⟨.publish, 32769, none, .explicitNone⟩
private def saTopicPlan : UPProtocol.Wires.E2E.Plan :=
  ⟨saTopicKey, [⟨"a", saPublisher, saTopicKey, .unconfigured⟩], .unconfigured⟩
private def saReplayTable : UPProtocol.Wires.Replay.Table :=
  ⟨saTopicPlan, fun _ => ⟨.topic, true, false, ⟨2, by decide, by decide⟩⟩, fun _ => {}⟩
private def saTopicBytes : Bytes :=
  let sender : UPProtocol.Wires.E2E.Sender :=
    ⟨.ofNat 32 ((UPProtocol.Wires.E2E.deriveID saTopicKey saPublisher).getD 0), 1, 0, 1, true⟩
  saToU8 ((UPProtocol.Wires.Native.emitValue saAgr sender false []).2.toOption.getD [])
private def saU8Id : UPProtocol.Wires.Native.Identity :=
  ⟨"u8", 1, 1, .scalar .u8 1 1, "abi", true⟩
private def saU8Agr : UPProtocol.Wires.Native.Agreement :=
  { saAgr with
    expected := saU8Id, built := saU8Id
    release := some ⟨saU8Id, 0xf0e2, [⟨0, 1⟩], "e2e-native-v1"⟩ }

private def saReceiveOutcome (r : Limits) (s : ShmSample)
    (sender : UPProtocol.Wires.E2E.RawSource) (status : Option Int32) (encoding : Nat)
    (writer : Option UPProtocol.Wires.Native.Writer) (m : UPProtocol.Wires.Native.Mode)
    (a : UPProtocol.Wires.Native.Agreement) (copy : SourceCopyOutcome) (now : Option Nat) :
    Except UPProtocol.Transport.Iceoryx2.Failure ProtectedDeliveryOutcome :=
  (receiveSourceAccessSample r s sender status encoding writer m a copy now (fun _ => true)).map
    ProtectedReceiveResult.outcome

private def saIsOk (x : Except UPProtocol.Transport.Iceoryx2.Failure ProtectedDeliveryOutcome)
    (want : ProtectedDeliveryOutcome) : Bool :=
  match x with
  | .ok got => got == want
  | .error _ => false

private def saIsErr {α : Type} (x : Except UPProtocol.Transport.Iceoryx2.Failure α)
    (want : UPProtocol.Transport.Iceoryx2.Failure) : Bool :=
  match x with
  | .error got => got == want
  | .ok _ => false

private def saCorruptTopic : Bytes :=
  match saTopicBytes with
  | b :: rest => (b ^^^ 0xff) :: rest
  | [] => []

/-- Profile-limit projection regression for `sampleToNativeFrame`: valid 56-byte `SourceAccess`
sample projects cleanly with `exclusive = false` and direct view refused (and delivers through
`receiveSourceAccessSample`), while a header at `2^64 - 40` (one-past-MAX overflow), a
zero-metadata frame, and a 64-byte region above the enclosing ceiling `M + P + A - 1 = 63` are
all refused at projection consistently with `physical`. -/
theorem sampleToNativeFrame_profileLimits_regression :
    let topHdrFrm : Frame :=
      ⟨drainEpochMax - 39, UPProtocol.Transport.Iceoryx2.header .littleEndian ⟨8, 8, 48, 8⟩, 128,
        List.replicate 8 0 ++ saValueReply⟩
    let topSample : ShmSample := ⟨topHdrFrm, 48, 48, 8, 3, .held, true⟩
    let noMetadata : ShmSample :=
      ⟨⟨64, UPProtocol.Transport.Iceoryx2.header .littleEndian ⟨0, 0, 48, 8⟩, 128, saValueReply⟩,
        48, 48, 8, 3, .sourceAccess, true⟩
    let baseFrm := (saSample saValueReply).frame
    let overlong : ShmSample :=
      { saSample saValueReply with
        frame := { baseFrm with region := baseFrm.region ++ List.replicate 8 0 }
        extent := 56 }
    ((match sampleToNativeFrame saLim (saSample saValueReply) saServer (some 0) 0xf0e2
        saGoodWriter with
      | .ok nf =>
        nf.base == 136 && nf.capacity == 48 && nf.initialized == 48 && nf.generation == 3 &&
          nf.exclusive == false && UPProtocol.Wires.Native.storageOK nf &&
          !UPProtocol.Wires.Native.permitted (.direct ⟨some 2, 2, false, 2⟩) saAgr nf &&
          (physical saLim (saSample saValueReply).frame).isOk
      | .error _ => false) &&
    saIsOk (saReceiveOutcome saLim (saSample saValueReply) saServer (some 0) 0xf0e2 saGoodWriter
      saReplyMode saAgr (.copied saValueReply) (some 99)) (.delivered .responseValue saValueReply) &&
    (sampleToNativeFrame saLim topSample saServer (some 0) 0xf0e2 saGoodWriter).isOk == false &&
    saIsErr (sampleToNativeFrame saLim noMetadata saServer (some 0) 0xf0e2 saGoodWriter) .extent &&
    saIsErr (physical saLim noMetadata.frame) .extent &&
    saIsErr (saReceiveOutcome saLim noMetadata saServer (some 0) 0xf0e2 saGoodWriter saReplyMode
      saAgr (.copied saValueReply) (some 99)) .extent &&
    saIsErr (sampleToNativeFrame saLim overlong saServer (some 0) 0xf0e2 saGoodWriter) .extent &&
    saIsErr (physical saLim overlong.frame) .extent &&
    saIsErr (saReceiveOutcome saLim overlong saServer (some 0) 0xf0e2 saGoodWriter saReplyMode
      saAgr (.copied saValueReply) (some 99)) .extent) = true := by
  decide +kernel

/-- Canonical `SourceAccess` protected reply regressions: valid reply delivers its 48-byte
image and returns the closing client update (blocking a second reply on the closed call);
missing writer, stale tie, closed call, direct path, encoding mismatch, mismatched snapshot
lengths, past deadline, failed clock, outer-status mismatch, torn protected copy, plain-route
torn/copied arrivals, and header-only failed reply all follow canonical `Native.assess`. -/
theorem sourceAccess_reply_admission_regression :
    let validRes :=
      receiveSourceAccessSample saLim (saSample saValueReply) saServer (some 0) 0xf0e2
        saGoodWriter saReplyMode saAgr (.copied saValueReply) (some 99) (fun _ => true)
    let closedReplayBlocked := match validRes with
      | .ok res =>
        res.outcome == .delivered .responseValue saValueReply &&
        match res.report.bind (·.client) with
        | some upd =>
          !upd.call.openCall &&
            saIsOk (saReceiveOutcome saLim (saSample saValueReply) saServer (some 0) 0xf0e2
              saGoodWriter (.reply upd.call upd.call.tenure) saAgr (.copied saValueReply)
              (some 99)) (.refused .wireRefused (some .tie))
        | none => false
      | .error _ => false
    let r (bs : Bytes) (w : Option UPProtocol.Wires.Native.Writer)
        (m : UPProtocol.Wires.Native.Mode) (a : UPProtocol.Wires.Native.Agreement := saAgr)
        (enc : Nat := 0xf0e2) (copy : SourceCopyOutcome := .copied saValueReply)
        (now : Option Nat := some 99) (st : Option Int32 := some 0) :=
      saReceiveOutcome saLim (saSample bs) saServer st enc w m a copy now
    (closedReplayBlocked &&
    saIsOk (r saValueReply none saReplyMode)
      (.refused .wireRefused (some .writer)) &&
    saIsOk (r saValueReply saGoodWriter (.reply saCall ⟨1, 10, 2⟩))
      (.refused .wireRefused (some .tie)) &&
    saIsOk (r saValueReply saGoodWriter (.reply { saCall with openCall := false } saCall.tenure))
      (.refused .wireRefused (some .tie)) &&
    saIsOk (r saValueReply saGoodWriter saReplyMode { saAgr with path := .direct ⟨some 1, 1, false, 1⟩ })
      (.refused .wireRefused (some .storage)) &&
    saIsOk (r saValueReply saGoodWriter saReplyMode saAgr 0xf0e3)
      (.refused .wireRefused (some .unprotected)) &&
    saIsOk (r [1, 2, 3, 4] saGoodWriter saReplyMode)
      (.refused .wireRefused (some .length)) &&
    saIsOk (r saValueReply saGoodWriter saReplyMode saAgr 0xf0e2 (.copied [1, 2, 3, 4]))
      (.refused .invalidE2eIntegrity (some (.wire .corrupt))) &&
    saIsOk (r saValueReply saGoodWriter saReplyMode saAgr 0xf0e2 (.copied saValueReply) (some 101))
      (.refused .wireRefused (some .deadline)) &&
    saIsOk (r saValueReply saGoodWriter saReplyMode saAgr 0xf0e2 (.copied saValueReply) none)
      (.refused .wireRefused (some .clock)) &&
    saIsOk (r saFailedReply saGoodWriter saReplyMode saAgr 0xf0e2 (.copied saFailedReply) (some 99)
        (some 0)) (.refused .wireRefused (some .outerStatus)) &&
    saIsOk (r saFailedReply saGoodWriter saReplyMode saAgr 0xf0e2 (.copied saFailedReply) (some 99)
        (some 5)) (.headerOnly .failed) &&
    saIsOk (r saValueReply saGoodWriter saReplyMode saAgr 0xf0e2 .torn)
      (.refused .invalidE2eIntegrity (some (.wire .corrupt))) &&
    saIsOk (r saValueReply saGoodWriter .plain saAgr 0xf0e2 .torn)
      (.refused .unprotectedRoute none) &&
    saIsOk (r saValueReply saGoodWriter .plain saAgr 0xf0e2 (.copied saValueReply))
      (.refused .unprotectedRoute none)) = true := by
  decide +kernel

/-- Canonical `SourceAccess` protected topic ingress regressions: valid topic delivers its
32-byte image and returns the replay receipt so a second receive on `receipt.table` fails with
`.replay .duplicate`; absent payload, setup failure, wrong extent (32-byte frame on a 33-byte
scalar-`u8` route), torn pre-copy missing writer, torn valid frame, and corrupt E2E snapshot
all resolve canonically with zero delivery. -/
theorem sourceAccess_topic_admission_regression :
    let firstRes :=
      receiveSourceAccessSample saLim (saSample saTopicBytes) saPublisher none 0xf0e2
        saGoodWriter (.ingress saReplayTable) saAgr (.copied saTopicBytes) none (fun _ => true)
    let replayBlocked := match firstRes with
      | .ok res =>
        res.outcome == .delivered .topicValue saTopicBytes &&
        match res.report.bind (·.update) with
        | some receipt =>
          saIsOk (saReceiveOutcome saLim (saSample saTopicBytes) saPublisher none 0xf0e2 saGoodWriter
            (.ingress receipt.table) saAgr (.copied saTopicBytes) none)
            (.refused .wireRefused (some (.replay .duplicate)))
        | none => false
      | .error _ => false
    let absentSample : ShmSample := { saSample [] with present := false }
    let u8Writer : Option UPProtocol.Wires.Native.Writer := some ⟨saU8Id, 1, none⟩
    (replayBlocked &&
    saIsOk (saReceiveOutcome saLim absentSample saPublisher none 0xf0e2 saGoodWriter
        (.ingress saReplayTable) saAgr (.copied saTopicBytes) none)
      (.refused .wireRefused (some .unprotected)) &&
    saIsOk (saReceiveOutcome saLim (saSample saTopicBytes) saPublisher none 0xf0e2 saGoodWriter
        (.ingress saReplayTable) { saAgr with release := none } (.copied saTopicBytes) none)
      (.refused .wireRefused
        (some (.setup { route := "demo", typeID := "empty", cause := .spans }))) &&
    saIsOk (saReceiveOutcome saLim (saSample saTopicBytes) saPublisher none 0xf0e2 u8Writer
        (.ingress saReplayTable) saU8Agr (.copied saTopicBytes) none)
      (.refused .wireRefused (some .length)) &&
    saIsOk (saReceiveOutcome saLim (saSample saTopicBytes) saPublisher none 0xf0e2 none
        (.ingress saReplayTable) saAgr .torn none)
      (.refused .wireRefused (some .writer)) &&
    saIsOk (saReceiveOutcome saLim (saSample saTopicBytes) saPublisher none 0xf0e2 saGoodWriter
        (.ingress saReplayTable) saAgr .torn none)
      (.refused .invalidE2eIntegrity (some (.wire .corrupt))) &&
    saIsOk (saReceiveOutcome saLim (saSample saTopicBytes) saPublisher none 0xf0e2 saGoodWriter
        (.ingress saReplayTable) saAgr (.copied saCorruptTopic) none)
      (.refused .invalidE2eIntegrity (some (.wire .corrupt)))) = true := by
  decide +kernel

private def checkPlacement (p : MappedPool) : Bool :=
  let tryAt := fun hb base =>
    (e03CheckedChannel.grantTransmit p hb base 4 2 e03RequestMsg).isOk
  -- A occupies [64,104) and [128,183). Each denial isolates one pairing.
  !tryAt 32 256 && !tryAt 176 256 && !tryAt 192 10 && !tryAt 256 182 &&
    !tryAt 64 128 && tryAt 24 183 && tryAt 192 256 &&
    !(e03CheckedChannel.grantTransmit p.toPool 192 256 4 2 e03RequestMsg).isOk

private def tenureTrace (ev : Signal) : Bool :=
  let ch := e03CheckedChannel
  let h := ch.handle
  (ZeroCopy.initial h).any fun p =>
  (ch.grantTransmit p 64 128 4 2 e03RequestMsg).toOption.any fun g =>
  (ch.writeTransmitWithWitness g e03PrefixedWitness [9, 8]).any fun a =>
  (ch.publishTransmit a ev).toOption.any fun sent =>
    let t : Ticket := ⟨g.grantKey, 0⟩
    let q := sent.state.pool
    let held := q.step h (.receive 0 false .normal)
    let pending := held.step h (.drop t)
    let freed := pending.step h (.complete t)
    sent.exposed && q.port.queued == [t] && held.port.held == [t] &&
      pending.port.pending == [t] && [g.pool, a.pool, q, held, pending].all checkPlacement &&
      freed.live.isEmpty && freed.returns == pending.returns + 1 &&
      (ch.grantTransmit freed 64 128 4 2 e03RequestMsg).toOption.any fun next =>
        next.grantKey.index == g.grantKey.index &&
          next.grantKey.generation == g.grantKey.generation + 1

/-- Both send statuses, both writer phases, all interest phases, endpoint adjacency,
a stripped ledger, and exact address reuse after physical return. -/
theorem tenure_controls : tenureTrace .normal ∧ tenureTrace .ackLost := by decide +kernel

private def provenanceChecks : Bool :=
  let ch := e03CheckedChannel
  let lim := { e03Limits with order := .bigEndian }
  if ok : checkLimitsForHandle lim ch.handle = none then
    let other : BoundChannel := ⟨ch.profile, lim, ch.decode, ok⟩
    (ZeroCopy.initial ch.handle).any fun p =>
    (ch.grantTransmit p 64 128 3 2 e03RequestMsg).toOption.any fun short =>
    (ch.grantTransmit p 64 128 4 2 e03RequestMsg).toOption.any fun g =>
    (ch.writeTransmitWithWitness g e03PrefixedWitness [9, 8]).any fun a =>
      let bad := fun (st : TransmitState e03SendHandle e03PrefixedDecoder) =>
        (writeTransmitWithWitness st e03PrefixedWitness [9, 8]).isNone &&
          (returnUnsent st).isNone
      (if fresh : short.phase = .granted then
        bad { short with metaLen := 4
                         codecVerified := fun init => by rw [fresh] at init; contradiction }
      else false) &&
      bad { g with base := 136 } && bad { g with headerBase := 72 } &&
      bad { g with limits := profileLimits lim } &&
      (other.writeTransmitWithWitness { g with limits := profileLimits lim }
        e03PrefixedWitness [9, 8]).isNone &&
      (other.returnUnsent { a with limits := profileLimits lim }).isNone &&
      (ch.returnUnsent { a with regionLen := 1 }).isNone &&
      (ch.returnUnsent { a with tokenSpan := none }).isNone &&
      (ch.returnUnsent { a with tokenSpan := some (0, 1) }).isNone &&
      (ch.returnUnsent { a with base := 136 }).isNone &&
      (ch.returnUnsent a).any fun done =>
        done.base == 128 && done.region == List.replicate 55 0 &&
        done.pool.live.isEmpty && done.pool.returns == a.pool.returns + 1
  else false

/-- Public header, base, metadata, order, token and wipe-length edits cannot
redirect the writer or let a truncated wipe free it. -/
theorem provenance_controls : provenanceChecks = true := by decide +kernel

/-- The E03 send route with two slots. -/
private def twoSlot : ProfileHandle :=
  { direction := .sendOnly
    declared := { e03Route with slots := 2 }
    core := ⟨{ e03Route with slots := 2 }, e03Cap, by decide⟩
    routeEq := rfl
    admitted := by decide }

/-- The E03 send route with a single slot, and its checked channel. -/
private def oneSlot : BoundChannel :=
  { profile :=
      { direction := .sendOnly
        declared := { e03Route with slots := 1 }
        core := ⟨{ e03Route with slots := 1 }, e03Cap, by decide⟩
        routeEq := rfl
        admitted := by decide }
    limits := e03Limits
    decode := e03PrefixedDecoder
    limitsMatched := rfl }

private def rawWriterChecks : Bool :=
  let h := twoSlot.core
  (ZeroCopy.initial h).any fun fresh =>
    let p0 : MappedPool := fresh
    let k : Key := ⟨h.route.number, 0, 1⟩
    let p1 := MappedPool.advance h p0 (.grant 2 e03RequestMsg)
    let p2 := MappedPool.advance h p1 (.edit k (.write [9, 8]))
    let p3 := MappedPool.advance h p2 (.giveBack k)
    let raw := MappedPool.step h p0 (.grant 2 e03RequestMsg)
    let free := fun (p : MappedPool) => p.cells.all (·.owner == .free)
    p0.live.isEmpty && p0.covered && free p0 &&
      raw.live.isEmpty && raw.covered && free raw && raw.returns == 0 &&
      [p1, p2, p3].all (fun p => p.live.isEmpty && p.covered && free p && p.returns == 0) &&
      (ZeroCopy.lookup h p1.toPool k).isNone &&
      (grantTransmit twoSlot e03PrefixedDecoder p3 e03Limits 64 128 4 2
        e03RequestMsg).toOption.any fun g => g.phase == .granted && g.grantKey.index == 0

/-- The two-slot E03 pool with an empty placement ledger: raw `grant`,
`edit` and `giveBack` change nothing through `step` or `advance`. No slot is taken, no return is
counted, the pool stays covered, and the checked `grantTransmit` still succeeds afterwards. -/
theorem raw_writer_controls : rawWriterChecks = true := by decide +kernel

private def wipedReturnChecks : Bool :=
  let ch := oneSlot
  (ZeroCopy.initial ch.handle).any fun fresh =>
  (ch.grantTransmit fresh 64 128 4 2 e03RequestMsg).toOption.any fun g =>
  (ch.writeTransmit g e03Decoded [0, 0x61, 0x62, 0x63] [9, 8] (some (1, 3))).any fun st =>
  (wipeUnsent st).any fun wiped =>
    let held := match ch.grantTransmit wiped.pool 64 128 4 2 e03RequestMsg with
      | .error .resourceExhausted => true
      | _ => false
    wiped.phase == .wiped && wiped.region == List.replicate 55 0 && held &&
      wiped.pool.cells.all (·.owner != .free) &&
      (wipeUnsent wiped).any (fun again => again.phase == .wiped &&
        again.region == wiped.region && again.pool.returns == wiped.pool.returns) &&
      (ch.returnUnsent wiped).any fun done =>
        done.phase == .returnedWiped && done.region == List.replicate 55 0 &&
          done.tokenSpan.isNone && done.grantAttrs.token.isNone &&
          done.pool.live.isEmpty && done.pool.returns == wiped.pool.returns + 1 &&
          done.pool.cells.all (·.owner == .free) &&
          (ch.returnUnsent st).any (fun direct => direct.region == done.region &&
            direct.pool.returns == done.pool.returns) &&
          (ch.returnUnsent done).isNone &&
          (ch.grantTransmit done.pool 64 128 4 2 e03RequestMsg).toOption.any fun next =>
            next.grantKey.index == g.grantKey.index &&
              next.grantKey.generation == g.grantKey.generation + 1

/-- The single-slot E03 pool: after the public `wipeUnsent` the slot is
still held (`RESOURCE_EXHAUSTED` for another grant), the wipe repeats to the same zero region,
and the checked `returnUnsent` frees the slot with one neutral return, exactly as a direct
return of the unwiped state does. A returned state cannot be returned twice, and the same slot
is granted again at the next generation. -/
theorem wiped_return_controls : wipedReturnChecks = true := by decide +kernel

private def grantCode {α : Type} : Except UCode α → UCode
  | .ok _ => .ok
  | .error c => c

/-- Neutral and checked profile grant codes on the open or closed E03 pool. -/
private def e03GrantCodes (closed : Bool) (size : Nat) : Option (UCode × UCode) := do
  let p ← ZeroCopy.initial e03SendHandle.core
  let q ← if closed then ZeroCopy.close p else some p
  return (grantCode (ZeroCopy.grant e03SendHandle.core q size e03RequestMsg),
    grantCode (e03CheckedChannel.grantTransmit q 64 128 4 size e03RequestMsg))

/-- Profile, neutral, and closed-pool profile grant codes once both E03 slots are granted. -/
private def e03FullCodes (size : Nat) : Option (UCode × UCode × UCode) := do
  let p ← ZeroCopy.initial e03SendHandle.core
  let g1 ← (e03CheckedChannel.grantTransmit p 64 128 4 2 e03RequestMsg).toOption
  let g2 ← (e03CheckedChannel.grantTransmit g1.pool 192 256 4 2 e03RequestMsg).toOption
  let z ← ZeroCopy.close g2.pool.toPool
  return (grantCode (e03CheckedChannel.grantTransmit g2.pool 320 384 4 size e03RequestMsg),
    grantCode (ZeroCopy.grant e03SendHandle.core g2.pool.toPool size e03RequestMsg),
    grantCode (e03CheckedChannel.grantTransmit z 320 384 4 size e03RequestMsg))

/-- On the closed E03 pool, whose slots held at most
32 bytes, a 33-byte request fails with `NOT_FOUND` (5) at the checked profile layer exactly
as at the neutral layer, never with `INVALID_ARGUMENT` (3). Controls: 2 bytes on the closed
pool is `NOT_FOUND`. On the open pool 33 bytes is still `INVALID_ARGUMENT` and 2 bytes is
granted. With no free slot, 2 bytes is `RESOURCE_EXHAUSTED` and 33 bytes `INVALID_ARGUMENT`
at both layers, and once that pool is closed both are `NOT_FOUND`, ahead of the ledger check
as well (`req~utransport-zerocopy-unknown-route-grant-not-found~1`,
`req~utransport-zerocopy-loan-too-large~2`, `req~utransport-zerocopy-loan-no-free-slot~2`). -/
theorem closed_oversize_not_found :
    e03SendHandle.core.route.maxBytes = 32 ∧
    e03GrantCodes true 33 = some (.notFound, .notFound) ∧
    e03GrantCodes true 2 = some (.notFound, .notFound) ∧
    e03GrantCodes false 33 = some (.invalidArgument, .invalidArgument) ∧
    e03GrantCodes false 2 = some (.ok, .ok) ∧
    e03FullCodes 2 = some (.resourceExhausted, .resourceExhausted, .notFound) ∧
    e03FullCodes 33 = some (.invalidArgument, .invalidArgument, .notFound) ∧
    UCode.notFound.toNat = 5 ∧ UCode.invalidArgument.toNat = 3 := by
  decide +kernel

/-- Receive-only E03 handle (same route and capability as `e03SendHandle`). -/
private def e03RecvHandle : ProfileHandle :=
  { direction := .receive
    declared := e03Route
    core := ⟨e03Route, e03Cap, by decide⟩
    routeEq := rfl
    admitted := by decide }

/-- Profile grant codes of a receive-only and a send-only E03 handle, with the neutral code,
on a fresh or closed pool. -/
private def e03DirectionCodes (closed : Bool) (size : Nat) : Option (UCode × UCode × UCode) := do
  let p ← ZeroCopy.initial e03SendHandle.core
  let q ← if closed then ZeroCopy.close p else some p
  return (grantCode (grantTransmit e03RecvHandle e03PrefixedDecoder q e03Limits 64 128 4 size
      e03RequestMsg),
    grantCode (e03CheckedChannel.grantTransmit q 64 128 4 size e03RequestMsg),
    grantCode (ZeroCopy.grant e03SendHandle.core q size e03RequestMsg))

/-- Precedence, decided. A receive-only profile handle holds no transmit
authority, so its slot request never reaches the binding's slot contract: on a known live route
it is the direction preflight `FAILED_PRECONDITION`, whether the request fits (2 bytes), sits
exactly at the slot maximum (32) or exceeds it (33). Only a sender-capable handle reaches the
size rule (`req~utransport-zerocopy-loan-too-large~2`: 33 is `INVALID_ARGUMENT`, 32 is granted),
where it agrees with the neutral `grant`. Route liveness comes first for every handle: on the
torn-down route every request of either direction is `NOT_FOUND`
(`req~utransport-zerocopy-unknown-route-grant-not-found~1`). -/
theorem receive_only_direction_precedence :
    e03DirectionCodes false 2 = some (.failedPrecondition, .ok, .ok) ∧
    e03DirectionCodes false 32 = some (.failedPrecondition, .ok, .ok) ∧
    e03DirectionCodes false 33 =
      some (.failedPrecondition, .invalidArgument, .invalidArgument) ∧
    e03DirectionCodes true 2 = some (.notFound, .notFound, .notFound) ∧
    e03DirectionCodes true 33 = some (.notFound, .notFound, .notFound) ∧
    UCode.failedPrecondition.toNat = 9 := by
  decide +kernel

private def labelOnly : ReleaseEvidence := { abiBits := 64, label := "0.11.0" }

private def recorded (bits : Nat) : ReleaseEvidence :=
  { abiBits := bits, label := "0.11.0", lockfile := some "Cargo.lock", patchOrder := some [] }

/-- Changing the release alone invalidates otherwise sufficient evidence. -/
theorem release_name_regression :
    profileClaim (recorded 64) e03Limits e03SendHandle.core = true ∧
    profileClaim { recorded 64 with label := "0.9.3" } e03Limits e03SendHandle.core = false ∧
    profileClaim { recorded 64 with label := "0.11.1" } e03Limits e03SendHandle.core = false ∧
    profileClaim { recorded 64 with label := "custom" } e03Limits e03SendHandle.core = false := by
  decide +kernel

/-- The E03 layout passes the arithmetic pairing check at the 64-bit ceiling and, rebuilt with
`withAddressMax`, at the 32-bit ceiling; a structure-updated 32-bit width is incoherent and
refused with `.width`. Only the 64-bit build with its lockfile and patch order recorded carries
the claim: no evidence makes the 32-bit pass a claim, and neither does the label alone. -/
theorem limits_pass_not_profile_claim :
    checkLimitsForHandle e03Limits e03SendHandle.core = none ∧
    checkLimitsForHandle (e03Limits.withAddressMax (2^32 - 1)) e03SendHandle.core = none ∧
    checkLimitsForHandle { e03Limits with addressMax := 2^32 - 1 } e03SendHandle.core =
      some .width ∧
    (∀ e : ReleaseEvidence,
      profileClaim e (e03Limits.withAddressMax (2^32 - 1)) e03SendHandle.core = false) ∧
    profileClaim labelOnly e03Limits e03SendHandle.core = false ∧
    profileClaim (recorded 32) e03Limits e03SendHandle.core = false ∧
    profileClaim (recorded 64) e03Limits e03SendHandle.core = true := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, fun e => ?_,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
  simp [profileClaim, Limits.withAddressMax]

/-- Regressions: incoherent and unsigned 64-bit limits, blank
evidence (empty or whitespace lockfile, empty label, blank patch name) never claim; the exact
recorded unpatched build does. -/
theorem claim_evidence_regression :
    let ok : ReleaseEvidence := recorded 64
    profileClaim ok { e03Limits with objectMax := 2^64 - 1 } e03SendHandle.core = false ∧
    profileClaim ok { e03Limits with signedDisplacements := false, objectMax := 2^64 - 1 }
      e03SendHandle.core = false ∧
    profileClaim { ok with lockfile := some "" } e03Limits e03SendHandle.core = false ∧
    profileClaim { ok with lockfile := some "   " } e03Limits e03SendHandle.core = false ∧
    profileClaim { ok with label := "" } e03Limits e03SendHandle.core = false ∧
    profileClaim { ok with label := " \t" } e03Limits e03SendHandle.core = false ∧
    profileClaim { ok with patchOrder := some [""] } e03Limits e03SendHandle.core = false ∧
    profileClaim { ok with patchOrder := some ["p1", " "] } e03Limits e03SendHandle.core =
      false ∧
    profileClaim { ok with patchOrder := some ["p1", "p2"] } e03Limits e03SendHandle.core =
      true ∧
    profileClaim ok e03Limits e03SendHandle.core = true := by
  decide +kernel

/-- The matching request binds. A mismatched bound refuses even when larger, and
alignment takes priority when both differ. -/
theorem channel_binding_controls :
    (e03CheckedHandle .bidirectional).any (fun h =>
      let check := fun (a n : Nat) =>
        checkLimitsForHandle { e03Limits with alignment := a, payload := n } h.core
      check 8 32 == none &&
      check 8 33 == some .extent && check 16 33 == some .alignment) = true := by
  decide +kernel

end Iceoryx2

end Transport

end Profile

end UPProtocol
