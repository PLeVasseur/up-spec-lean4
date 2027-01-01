-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Thm.Profile.Transport.LoLa

/-!
# Executable ground tests and concrete regressions for `UPProtocol.Thm.Profile.Transport.LoLa`

Relocated from `UPProtocol.Thm.Profile.Transport.LoLa` so `UPProtocol/Thm/` holds strictly symbolic parameterized theorems.
-/

namespace UPProtocol

namespace Profile

namespace Transport

namespace LoLa
open UPProtocol.Transport
open UPProtocol.Transport.LoLa
open UPProtocol.Profile.Transport.Metadata
open UPProtocol.Profile.Transport.Routes

private def fixture : Route :=
  { number := 11, source := ⟨"device1", 0x3BA, 1, 3, 0x9876⟩, storage := .zeroCopy,
    maxBytes := 32, depth := 2, fixed := true, encoding := 1 }

private def sampleMsg : Message :=
  { id := ⟨0x01930000000071E6, 0x9342EF17E6C3D410⟩, kind := .publish,
    source := fixture.source, encoding := some 1, payload := some [7] }

private def rawSample (hint : Uri) (tag : UInt8) : Bytes :=
  let p := partsOf { sampleMsg with source := hint } [tag]
  assemble p (header p 64 8)

private def parseSample (bs : Bytes) : Option Metadata.Decoded :=
  if bs == [1] then some { attributes := { sampleMsg with payload := none }, present := some true }
  else none

private def trial (fuel : Nat) (delivery := Delivery.pull)
    (methods : List Delivery := [.pull]) : Option ProfileSetup := do
  let ph ← admitProfileRoute .receive { fixture with delivery }
    { storage := .zeroCopy, methods }
  rustSetup ph { metadata := 8, payload := 32, alignment := 8 } 64 [] ⟨2, fuel, 2⟩

-- A wildcard source is syntactically valid but cannot pass checked inspection.
#guard
    ((trial 1).any fun cfg =>
      let bs := rawSample { fixture.source with authority := "*" } 1
      let s : Receiver cfg := { queue := [bs] }
      let held : Receiver cfg := { queue := [], next := 1, retained := [(0, 11, bs)] }
      let expected : Receiver cfg :=
        { queue := [], next := 1, pending := [(0, bs)], counts := [(11, .envelope)] }
      (inspect cfg.limits 64 bs).isSome && (inspectChecked cfg.limits 64 bs).isNone &&
        pull cfg parseSample true s == (.workLimit, expected) &&
        revisit cfg parseSample held 0 == some (.workLimit, expected))

#guard
  let cap : Capability := { storage := .zeroCopy }
  let r : Limits := { metadata := 1, payload := 32, alignment := 8 }
  (admitProfileRoute .sendOnly fixture cap).any (fun h =>
    (rustSetup h r 64 [] ⟨2, 1, 2⟩).isNone) &&
  (admitProfileRoute .receive fixture cap).any (fun h =>
    (rustSetup h { r with metadataRequired := false } 64 [] ⟨2, 1, 2⟩).isNone) &&
  (trial 0).isNone

#guard (trial 1).any fun cfg =>
  let good := rawSample fixture.source 1
  let (res, t) := pull cfg parseSample false { queue := [[], good] }
  res == .workLimit && t.queue == [good] && t.pending == [(0, [])] && t.next == 1 &&
    (complete (cfg := cfg) { t with pending := [(0, []), (1, []), (2, [])] } 0).isNone

private def deniedTrace (methods : List Delivery) (expected : UCode) : Bool :=
  (trial 2 .retained methods).any fun cfg =>
    let s : Receiver cfg := { queue := [[0]] }
    pull cfg parseSample false s == (.denied expected, s) &&
      revisit cfg parseSample s 0 == some (.denied expected, s)

/-- Availability differs from selection. Neither denial can dequeue even a bad header. -/
theorem method_controls :
    deniedTrace [.retained] .unimplemented = true ∧
    deniedTrace [.pull, .retained] .failedPrecondition = true := by decide +kernel

private def retainedTrace (fuel : Nat) (tag : UInt8) : Bool :=
  (trial fuel).any fun cfg =>
    let bs := rawSample { fixture.source with authority := "device2" } tag
    let good := rawSample fixture.source 1
    let start : Receiver cfg := { queue := [bs] }
    let first := pull cfg parseSample true start
    first.2.retained == [(0, 11, bs)] &&
    (revisit cfg parseSample { first.2 with queue := [good] } 0).any fun (res, after) =>
      after.retained.isEmpty && after.releases == {} &&
      if tag == 1 then
        res == .frame 0 sampleMsg && after.held == [(0, bs)] && after.queue == [good]
      else
        after.pending == [(0, bs)] && after.counts == [(11, .element .decode)] &&
        if fuel == 1 then res == .workLimit && after.queue == [good] && after.next == 1
        else res == .frame 1 sampleMsg && after.held == [(1, good)] && after.next == 2 &&
          (complete after 0).any fun done =>
            done.releases == ⟨1, 1⟩ && (complete done 0).isNone && (complete done 2).isNone

#guard retainedTrace 1 1

#guard retainedTrace 1 0

#guard retainedTrace 2 0

/-- Increasing physical capacity, changing the mapping residue or offering a variable
slot cannot silently change the declared fixed route. -/
theorem static_route_controls :
    let route : Route :=
      { number := 7, source := ⟨"a", 1, 1, 1, 32768⟩, storage := .zeroCopy, fixed := true }
    let check := fun (rt : Route) (n other : Nat) =>
      (admitProfileRoute .receive rt { storage := .zeroCopy }).bind fun ph =>
        rustSetup ph { metadata := 8, payload := n, alignment := 8 } 64 [other] ⟨1, 1, 1⟩
    (check route 64 72).isSome = true ∧ (check route 65 72).isNone = true ∧
    (check route 64 73).isNone = true ∧
    (check { route with fixed := false } 64 72).isNone = true := by decide +kernel

#guard newestBatch 2 [[1]] [[2],[3],[4]] == ([[4],[3]],2)

#guard !strideOK ⟨1,1,1,255,true⟩ ⟨1,0,32,7,0⟩ 224 32 []

#guard strideOK ⟨1,1,1,255,true⟩ ⟨1,1,31,6,0⟩ 224 32 []

private def readyTx : Channel := ⟨3,false,true,none,0,[],[],false,2⟩

private def heldTx := (trySlot readyTx 3 9 1 2 false).1

private def failedTx := (finishSlot {heldTx with contents := [8,9]} ⟨3,9,0⟩ false none false).1

#guard !(trySlot {readyTx with live := false} 3 9 1 2 true).2

#guard !(trySlot heldTx 3 10 1 2 true).2 && (trySlot heldTx 3 10 1 2 true).1.wake

#guard failedTx.contents == [0,0] && failedTx.awaiting == [⟨3,9,0⟩]

#guard (finishSlot heldTx ⟨3,9,0⟩ false (some [1,2]) true).2 == none

#guard returnedSlot failedTx ⟨2,9,0⟩ true == failedTx

#guard !deleteChannel {failedTx with closing := true,live := false} 0 0

#guard deleteChannel {returnedSlot failedTx ⟨3,9,0⟩ true with closing := true,live := false} 0 0

-- Channel & fixed-stride regression guards: closing+exposed preserves contents & reports `none`;
-- non-live never publishes; awaiting blocks other owners; zero/mismatched stride refused;
-- fixed-stride pull rejects unpadded frames matching `screenedSample`.
#guard
  let finCE := finishSlot { heldTx with closing := true } ⟨3,9,0⟩ false (some [0x5A, 0x5A]) true
  let finNoneExp := finishSlot { heldTx with contents := [0x5A, 0x5A] } ⟨3,9,0⟩ false none true
  let finNonLive := finishSlot { heldTx with live := false } ⟨3,9,0⟩ false (some [0x5A, 0x5A]) false
  let pub1 := (finishSlot heldTx ⟨3,9,0⟩ false (some [0x5A, 0x5A]) false).1
  finCE.2 == none && finCE.1.contents == [0x5A, 0x5A] &&
    finNoneExp.2 == none && finNoneExp.1.contents == [0x5A, 0x5A] &&
    finNonLive.2 == some false && finNonLive.1.contents == [0, 0] &&
    !(trySlot pub1 3 10 2 2 false).2 && pub1.contents == [0x5A, 0x5A] &&
    !(trySlot readyTx 3 9 0 0 false).2 && !(trySlot readyTx 3 9 2 4 false).2 &&
    ((trial 1).any fun cfg =>
      let bs := rawSample fixture.source 1
      let (res, t) := pull cfg parseSample false { queue := [bs] } (some (bs.length + 8))
      res == .workLimit && t.counts == [(11, .envelope)] &&
        match screenedSample cfg parseSample (bs.length + 8) bs with
        | .error .envelope => true
        | _ => false)

end LoLa

end Transport

end Profile

end UPProtocol
