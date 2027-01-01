-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Thm.Safety.Custody

/-!
# Executable ground tests and concrete regressions for `UPProtocol.Thm.Safety.Custody`

Relocated from `UPProtocol.Thm.Safety.Custody` so `UPProtocol/Thm/` holds strictly symbolic parameterized theorems.
-/

namespace UPProtocol

namespace Platform

#guard (transportOrigin 0).isNone

#guard (transportOrigin (2^64)).isNone

#guard (transportOrigin (2^64 - 1)).isSome

#guard clearedImage [true, false, false, false, true, false] [7, 170, 85, 17, 8, 99] ==
       [7, 0, 0, 0, 8, 0]

#guard !extentAllowed false none (some 0)

#guard extentAllowed true (some 0) (some 0)

#guard !extentAllowed true (some 2) (some 1)

#guard extentAllowed false (some 2) (some 1)

#guard !extentAllowed false (some 1) (some 2)

private def bank? : Option Bank := (transportOrigin 1).map fun o => ⟨o, 9, 0, []⟩

#guard bank?.any fun b =>
  let draw := fromBytes .basicsV7 1 1 true (List.replicate 8 255)
  let full := { b with history := [⟨1000, 4095, 1⟩] }
  (bindRoute b none 3).isNone && (bindRoute b (some b) 3).isSome &&
  (issueDurable b (some b) 0 1 1 (some 1000) draw).2.isSome &&
  issueDurable full (some full) 1 1 1 (some 1000) draw == (full, none) &&
  issueDurable full (some full) 1 1 1 (some 999) draw == (full, none) &&
  issueDurable full (some full) 0 1 1 (some 1001) draw == (full, none) &&
  (issueDurable full (some full) 1 1 1 (some 1001) draw).2.isSome

private def route : Transport.Route :=
  { number := 3, source := ⟨"", 1, 1, 1, 32769⟩, storage := .zeroCopy, policy := .evict }

/-- Drive the real queue through overload, return refusal, confirmation and close. -/
theorem overrun_and_cleanup :
    (do
      let b ← bank?
      let (_, id) ← bindRoute b (some b) 3
      let h ← Transport.admitRoute route { storage := .zeroCopy }
      let s := ChannelState.mk id (h.route, h.capability) 7 none {} [] 0 2
      let a := (offerSample s id h 0 .normal).2
      let p := (offerSample a id h 1 .ackLost).2
      let lost ← p.loss.head?
      let back ← returnSample p id lost true
      let (status, some t, held) := takeOwnedSample back id h 0 false | none
      let (closed, endState) := controlRoute held id h .close none
      return p.port.pending == [lost] && p.port.tickets.length == 2 &&
        (returnSample p id lost false).isNone && (returnSample back id lost true).isNone &&
        status == .ok && t.key.index == 1 && closed == some .ok && endState.port.held == [t]
      : Option Bool) = some true := by decide +kernel

/-- A foreign pool cannot consume this private writer. The matching pool releases it once. -/
theorem mismatched_pool_and_return :
    (do
      let h ← Transport.admitRoute route { storage := .zeroCopy }
      let p ← Transport.ZeroCopy.initial h
      let m : Transport.Message := { id := ⟨0, 0⟩, kind := .publish, source := route.source }
      let .ok (k, loan) := Transport.ZeroCopy.grant h p 0 m | none
      let foreign := { loan with bound := ({ route with number := 4 }, h.capability) }
      let returned ← Transport.ZeroCopy.giveBack h loan k
      return (Transport.ZeroCopy.giveBack h foreign k).isNone &&
        (Transport.ZeroCopy.giveBack h returned k).isNone && returned.returns == 1
      : Option Bool) = some true := by decide +kernel

private def lease : LeaseFacts := ⟨9, 7, 1, 0, 8, true, 1, 0, 0, 0, false⟩

#guard bank?.any fun b =>
  let exhausted := { b with high := 2^64 - 1 }
  (bindRoute exhausted (some exhausted) 1).isNone

#guard bank?.any fun b =>
  let target : TargetParams := ⟨.bits32, .littleEndian, none, none, 8, true, false, 256⟩
  let a : NativeAbiDescriptor := ⟨1, 0, 4, 5, 1, .bits32, .littleEndian, [0], 8, 8⟩
  let r : Region := ⟨9, 7, 1, .rx, 0, 4096, 8, 8, 1, 8⟩
  let id : Binding := ⟨b.origin, b.bank, 3, 1⟩
  let t : Transport.Ticket := ⟨⟨3, 0, 1⟩, 0⟩
  let spec := { route with wire := .native 4 8 8, encoding := 0, maxBytes := 8, slots := 1 }
  let cap : Transport.Capability := { storage := .zeroCopy, layouts := [4] }
  let s := ChannelState.mk id (spec, cap) 7 (some (a, r)) { held := [t] } [] 1 1
  let bad := { a with encoding := 2 }
  let badRoute := { spec with encoding := 2 }
  typedRead target [a] a r lease s id t &&
    !typedRead target [bad] bad r lease
      { s with contract := (badRoute, cap), native := some (bad, r) } id t &&
    !typedRead target [a] a r lease s { id with bank := 10 } t &&
    !typedRead target [a] a r { lease with returned := true } s id t &&
    !typedRead target [a] a r lease { s with port := {} } id t &&
    !typedRead target [{ a with abi := 6 }] a r lease s id t

#guard bank?.any fun b =>
  let spec := { route with wire := .native 4 8 8 }
  (Transport.admitRoute spec { storage := .zeroCopy, layouts := [4] }).any fun h =>
    let site : TargetParams := ⟨.bits32, .littleEndian, none, none, 8, true, false, 256⟩
    let a : NativeAbiDescriptor := ⟨1, 0, 4, 5, 1, .bits32, .littleEndian, [0], 8, 8⟩
    let r : Region := ⟨9, 7, 1, .rx, 0, 4096, 128, 64, 2, 8⟩
    let id : Binding := ⟨b.origin, b.bank, 3, 1⟩
    let t : Transport.Ticket := ⟨⟨3, 1, 1⟩, 0⟩
    let s := ChannelState.mk id (h.route, h.capability) 7 (some (a, r)) { held := [t] } [] 1 1
    let read := fun (v : Region) n =>
      typedRead site [a] a v { lease with backing := v.backing, slot := 1, initialized := n } s id t
    !read { r with stride := 8 } 16 && !read { r with backing := 8 } 72 &&
      !read { r with base := 8192 } 72 && !read r 16 && !read r 71 && read r 72

#guard let l := { lease with returned := true, readers := 0 }
       let r : Region := ⟨9,7,1,.rx,0,4096,8,8,1,8⟩
       let w : SlotWipe := ⟨r,0,List.replicate 8 0⟩
       let clear := recycle r l ⟨1,true,0⟩
       clear w && !clear { w with bytes := [] } && !clear { w with bytes := [0,0] } &&
         !clear { w with bytes := [0,0,0,0,0,0,0,1] } && !clear { w with slot := 1 } &&
         !clear { w with region.backing := 10 } && !clear { w with region.mapping := 8 } &&
         !clear { w with region.generation := 2 } && !clear { w with region.stride := 2 } &&
         !recycle r l ⟨1,true,1⟩ w && !recycle r lease ⟨1,true,0⟩ w &&
         !recycle r {l with initialized := 2} ⟨1,true,0⟩ { w with bytes := [0,0] } &&
         recycle r {l with initialized := 2} ⟨1,true,0⟩ w

#guard bank?.any fun b =>
  let id : Binding := ⟨b.origin, b.bank, 3, 1⟩
  let d : Drain := ⟨id,.send,1,0,[],none⟩
  (reserveCredit d id .send 1).any fun issued =>
    let (m, closing) := sealDrain issued
    let done := confirm closing id .send 1 true
    !drained closing m && drained done m && !drained { done with side := .receive } m &&
      (reserveCredit (confirm issued id .send 1 true) id .send 1).isNone &&
      !(drained (confirm closing id .receive 1 true) m)

#guard bank?.any fun b =>
  let id : Binding := ⟨b.origin, b.bank, 3, 1⟩
  let q : Reservation := ⟨id,(0,72),8,1,0,1,true⟩
  reserveRoute route q id 200 && !reserveRoute route { q with first := (0,71) } id 200 &&
    !reserveRoute route q { id with route := 4 } 200 &&
    !reserveRoute route { q with alignment := 6 } id 200 &&
    !reserveRoute route { q with retained := 1 } id 200

#guard bank?.any fun b =>
  let id : Binding := ⟨b.origin, b.bank, 3, 1⟩
  let q : Reservation := ⟨id,(0,72),16,1,0,1,true⟩
  let r := { route with alignment := 16, maxBytes := 16 }
  let q' := { q with first := (0,73), alignment := 8 }
  let r' := { route with slots := 4 }
  slotOrigin r q == 80 && slotAddr r q 1 == 96 &&
    [103,104,111].all (fun n => !reserveRoute r q id n) && reserveRoute r q id 112 &&
    !reserveRoute r' q' id 329 && reserveRoute r' q' id 336 &&
    !reserveRoute { r' with alignment := 16 } { q' with first := (0,72) } id 336

#guard let l : Listener := { generation := 3, work := [1,2] }
       let p := notify l 2 3
       let endState := retireListener p 3 true
       p.work == [2,3] && p.lag == 1 && !retireReady (retireListener endState 3 false) &&
         (pollOne [p,l] true).map (·.faults) == [0,1]

#guard bank?.any fun b =>
  let id : Binding := ⟨b.origin,b.bank,3,1⟩
  let q : Reservation := ⟨id,(0,72),8,1,0,1,true⟩
  let r := { route with slots := 4 }
  !reserveRoute r q id 256 && !reserveRoute r q id 327 && reserveRoute r q id 328 &&
    !reserveRoute r {q with senders := 4} id 328 &&
    !reserveRoute r {q with returns := 0} id 328 &&
    (Transport.admitRoute r {storage := .zeroCopy, backingBytes := 328}).any fun h =>
      let ch := ChannelState.mk id (h.route,h.capability) 7 none {} [] 0 1
      let (status, next) := offerSample ch id h 3 .normal
      status == .ok && next.port.queued.any (·.key.index == 3)

#guard let l := notify {generation := 3} 2 1
       let waiting := retireListener l 3 true
       let lost := notify l 0 2
       l.wake && lost.wake && lost.lag == 2 && !(notify {generation := 3} 0 1).wake &&
         [retireListener waiting 3 false, retireListener l 3 false, waiting].all fun closing =>
           acknowledge closing 3 == closing && [true,false].all fun failed =>
             (pollOne [closing] failed).any fun last =>
               last.wake && !retireReady last && !retireReady (acknowledge last 4) &&
                 retireReady (acknowledge last 3) && last.faults == (if failed then 1 else 0)

end Platform

end UPProtocol
