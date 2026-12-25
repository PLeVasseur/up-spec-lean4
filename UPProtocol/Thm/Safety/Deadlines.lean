import UPProtocol.Spec.Safety.Deadlines

/-! # Rounding, aging, retry and commitment -/
namespace UPProtocol.Platform

/-- The ceiling is the unique positive representable millisecond covering the last nanosecond. -/
theorem duration_ceiling (n m : Nat) (h : durationMs n = some m) :
    0 < m ∧ m < 2^32 ∧ (m - 1) * 1000000 < n ∧ n ≤ m * 1000000 := by
  simp [durationMs] at h
  omega

/-- Refuse an expired arrival even if subtraction would saturate to zero. -/
theorem expired_arrival (w b : ClockSource) (u t : Reading) (created ttl skew now : Nat)
    (read : sample? .unixMs w u = some now) (expired : created + ttl < now) :
    anchor w b u t created ttl skew = none := by
  cases h : sample? .bootMs b t <;> simp [anchor, read, h, Nat.not_le.mpr expired, guard]

/-- A retry consumes the original budget on the same clock. -/
theorem retry_cutoff (d e : BootDeadline) (c : ClockSource) (r : Reading)
    (h : resumeCall d c r = some e) :
    e.expires = d.expires ∧ e.source = d.source ∧ c = d.source ∧ d.held ≤ e.held := by
  simp [resumeCall, guard, Option.bind_eq_some_iff, failure, Alternative.failure] at h
  obtain ⟨a, _, _, b, rfl⟩ := h
  exact ⟨rfl, rfl, a, b⟩

/-- Settlement records at most one terminal result. -/
theorem settled_once (x : Option Basics.UAttributes) (y : Option ReplyArrival)
    (wake : Bool) (g : Nat)
    (c : ClockSource) (r : Reading) :
    settleCall (.done x wake) g c r y = .done x wake := rfl

/-- Acceptance requires an admitted terminal observation and an eligible message. -/
theorem accepted_iff (a : ReplyArrival) :
    a.accepted ↔ a.kind = .terminal true ∧ a.admitted ∧
      Basics.Rpc.preRoute ⟨some a.attributes, a.payload⟩ a.wall false true = .ok := by
  simp [ReplyArrival.accepted]

/-- No recovered sample can undo a required clock failure. -/
theorem failed_read (g : Nat) (q : Basics.UAttributes) (c : ClockSource) (r : Reading)
    (d : BootDeadline) (failed : resumeCall d c r = none) (reply : Option ReplyArrival)
    (selected : reply.all (fun a => Basics.Rpc.clientKey q a.attributes)) :
    settleCall (.pending g q d) g c r reply = .done none true := by
  cases reply <;> simp_all [settleCall]

/-- A committed matching answer has priority over a simultaneous timer. -/
theorem committed_tie (q : Basics.UAttributes) (a : ReplyArrival) (g : Nat)
    (c : ClockSource) (r : Reading) (d t : BootDeadline) (sample : resumeCall d c r = some t)
    (tie : t.held = t.expires) (key : Basics.Rpc.clientKey q a.attributes) (ok : a.accepted) :
    settleCall (.pending g q d) g c r (some a) = .done (some a.attributes) true := by
  simp [settleCall, sample, tie, key, ok]

/-- Without an accepted answer, equality leaves a later event at that same instant eligible. -/
theorem idle_tie (q : Basics.UAttributes) (g : Nat) (c : ClockSource) (r : Reading)
    (d t : BootDeadline) (sample : resumeCall d c r = some t) (tie : t.held = t.expires) :
    settleCall (.pending g q d) g c r none = .pending g q t := by
  simp [settleCall, sample, tie]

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

end UPProtocol.Platform

namespace UPProtocol.Platform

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

theorem wait_cutoff (s : Safety.WaitSetup) (d : BootDeadline) (w : AdmittedWait)
    (opened : bootWait s d = some w) :
    w.domain = .bootMs ∧ w.loop.deadline = d.expires := by
  unfold bootWait openWait at opened
  split at opened
  · rename_i inTime
    split at opened
    · simp [Safety.admitWait] at opened
      rw [← opened.2]
      exact ⟨rfl, Nat.add_sub_of_le inTime⟩
    · contradiction
  · contradiction

theorem peer_isolation (p : Pending) (peer : String × Nat) (g : Nat)
    (a : ReplyArrival) (c : ClockSource) (r : Reading) (bad : peer ≠ p.peer) :
    commitResponse p peer g a c r = p := by
  cases h : p.state <;> simp [commitResponse, h, bad]

theorem demux_cardinality (ps : List Pending) (peer : String × Nat) (g : Nat)
    (a : ReplyArrival) (c : ClockSource) (r : Reading) :
    (demux ps peer g a c r).length = ps.length := by
  simp only [demux]
  split <;> simp

theorem call_wake_debt (p : Pending) (a : Option Basics.UAttributes)
    (h : p.state = .done a true) : retireCall p false = some p := by simp [retireCall, h]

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

end UPProtocol.Platform
