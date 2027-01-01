-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Thm.Safety.Deadlines

/-!
# Executable ground tests and concrete regressions for `UPProtocol.Thm.Safety.Deadlines`

Relocated from `UPProtocol.Thm.Safety.Deadlines` so `UPProtocol/Thm/` holds strictly symbolic parameterized theorems.
-/

namespace UPProtocol

namespace Platform

#guard durationMs 0 == none

#guard durationMs 1 == some 1

#guard durationMs 1000001 == some 2

#guard durationMs ((2^32 - 1) * 1000000 + 1) == none

private def clock : ClockSource := ⟨7, 1, ⟨1000000, 65535⟩, 65535⟩

private def tick (n : Nat) : Reading := ⟨.bootMs, 7, 1, some n⟩

private def arrival (wall : Nat) : Option BootDeadline :=
  anchor clock clock ⟨.unixMs, 7, 1, some wall⟩ (tick 5000) 1000 100 10

#guard arrival 1080 == some ⟨clock, 5000, 5020⟩

#guard arrival 1101 == none

#guard arrival 989 == none

#guard arrival 990 == some ⟨clock, 5000, 5100⟩

#guard (arrival 1080).bind (resumeCall · clock { tick 5000 with domain := .monoMs }) == none

#guard (arrival 1080).bind (resumeCall · { clock with generation := 2 } (tick 5010)) == none

#guard (arrival 1080).bind (resumeCall · clock (tick 4999)) == none

#guard (arrival 1080).bind (resumeCall · clock { tick 5000 with value := none }) == none

#guard let s := CallState.pending 1 { kind := .request } ⟨clock, 5000, 5020⟩
       settleCall s 1 clock (tick 5021) none == .done none true &&
       settleCall s 2 clock (tick 5021) none == s &&
       settleCall s 1 clock { tick 5000 with value := none } none == .done none true

#guard let q : Basics.UAttributes :=
         { kind := .request, id := some (Basics.V7.mk 1000 0 1).pack, priority := 5, ttl := 100
           source := some ⟨"", 1, 1, 1, 0⟩, sink := some ⟨"", 1, 1, 1, 1⟩ }
       let r : Basics.UAttributes :=
         { kind := .response, id := some (Basics.V7.mk 1100 0 1).pack, requestId := q.id
           priority := q.priority, ttl := q.ttl, source := q.sink, sink := q.source
           commstatus := some 0 }
       let s := CallState.pending 7 q ⟨clock, 5000, 5020⟩
       let a : ReplyArrival := ⟨r, none, 1100, .terminal true, true⟩
       settleCall s 7 clock (tick 5020) (some a) == .done (some r) true &&
         settleCall s 7 clock (tick 5021) (some a) == .done none true &&
         settleCall s 7 clock (tick 5020) (some { a with attributes.requestId := none }) == s

private def slot (n : Fin (2^62)) : Pending :=
  let q : Basics.UAttributes :=
    { kind := .request, id := some (Basics.V7.mk 1 0 n).pack
      source := some ⟨"client",1,1,1,0⟩, sink := some ⟨"server",1,1,1,1⟩
      priority := 5, ttl := 20 }
  ⟨("server", 2), 1, q, .pending 1 q ⟨clock, 5, 25⟩⟩

private def answer (p : Pending) : Basics.UAttributes :=
  { kind := .response, id := some (Basics.V7.mk 2 0 9).pack, requestId := p.request.id
    source := p.request.sink, sink := p.request.source }

#guard let ps := [slot 1,slot 2,slot 3,slot 4]
       let a := answer (slot 3)
       let finish := fun table peer gen r =>
         demux table peer gen ⟨a,none,21,.terminal true,true⟩ clock r
       let good := ("server",2)
       let done := finish ps good 1 (tick 25)
       finish ps good 2 (tick 25) == ps && finish ps ("server",3) 1 (tick 25) == ps &&
         done == [slot 1,slot 2,{ slot 3 with state := .done (some a) true },slot 4] &&
         finish done good 1 (tick 26) == done &&
         finish ps good 1 (tick 26) ==
           [slot 1,slot 2,{ slot 3 with state := .done none true },slot 4]

#guard let p := slot 3
       let a := answer p
       [a, {a with priority := 5, ttl := 20},
         {a with priority := 5, ttl := 20, commstatus := some (-71)}].all fun reply =>
         let event : ReplyArrival := ⟨reply,none,21,.terminal true,true⟩
         !Basics.Rpc.providerReply p.request reply && [24,25].all fun n =>
           settleCall p.state 1 clock (tick n) (some event) == .done (some reply) true &&
           (commitResponse p p.peer 1 event clock (tick n)).state == .done (some reply) true

#guard let p := slot 3
       let a : ReplyArrival := ⟨{answer p with ttl := 20},none,21,.terminal true,true⟩
       let read := {tick 24 with value := none}
       let failed := commitResponse p p.peer 1 a clock read
       failed.state == .done none true && (retireCall failed false).isSome &&
         (retireCall failed true).isNone && commitResponse failed p.peer 1 a clock (tick 24) ==
           failed && commitResponse p p.peer 2 a clock read == p &&
         commitResponse p ("server",3) 1 a clock read == p

#guard let p := slot 3
       let ok : ReplyArrival := ⟨{answer p with ttl := 20},none,21,.terminal true,true⟩
       [{ok with attributes.id := none}, {ok with wall := 23}, {ok with admitted := false},
        {ok with kind := .terminal false}, {ok with kind := .provisional},
        {ok with kind := .advisory}].all fun bad =>
         let held := commitResponse p p.peer 1 bad clock (tick 25)
         held.state == .pending 1 p.request ⟨clock,25,25⟩ &&
           (commitResponse held p.peer 1 ok clock (tick 25)).state ==
             .done (some ok.attributes) true

end Platform

end UPProtocol
