-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Thm.Safety.Trace

/-!
# Executable ground tests and concrete regressions for `UPProtocol.Thm.Safety.Trace`

Relocated from `UPProtocol.Thm.Safety.Trace` so `UPProtocol/Thm/` holds strictly symbolic parameterized theorems.
-/

namespace UPProtocol

namespace Safety

namespace ReceiverChecks

private def timing : Timing :=
  { clock := ⟨1, 65535⟩, binding := .pull true, deadline := 1024, latency := 24,
    resolution := 2, publication := some 10 }

private def budget : Budget :=
  { period := 980, jitter := 20, readDelay := 20, reaction := 30,
    routeLimit := 1134, ftti := 1134 }

private def path (op : Operation) (i : Nat) : Path :=
  { operation := op, worker := i, dispatch := i + 1, wake := i + 2,
    callback := i + 3, atomic := i + 4, waitsFor := none }

private def graph : Graph :=
  { edges := [(54, 75), (75, 76)], named := [76],
    paths := [path .traffic 10, path .arrival 20, path .deadline 30, path .health 40,
      path .send 100, path .drop 110, path .handoff 120, path .expiry 130,
      path .peerFailure 140, path .capacity 150,
      { path (.release .element) 50 with waitsFor := some 76 }, path (.release .binding) 60,
      { path (.release .element) 80 with index := 1 },
      { path (.release .binding) 90 with index := 1 }] }

private def memory : Access :=
  { transport := 1, level := some .b, writer := some .qm, readerRegion := 21,
    peerRegion := 22, immutable := true, protectedCopy := true, serviceWriters := [8] }

private def publisher : Basics.UUri :=
  { authorityName := "publisher.example", typeId := 0x1234, instanceId := 1,
    major := 1, resourceId := 0x8001 }

private def formats : Formats := ⟨0xf001, 0xf002, 0xf003, [0xf004], true⟩

private def channel : Channel :=
  { source := publisher, resource := 0x8001, locality := .explicitNone, peer := .explicitNone,
    dataId := 0x75B13AE9, maxInner := 8, formats,
    increasing := true, limit := 2 }

private def pkg : Package :=
  { id := 7, revision := 2, imageRevision := 14, locked := true, provider := 4, epoch := 42,
    writer := 8, context := 6, routeKey := 19, channel, timing, budget, slots := 2, graph, memory,
    costs := { dispatch := 4, fixed := 6, slot := 2, perByte := 1 } }

private def platform : Boundaries :=
  { fresh := fun region n => decide (region = 21 ∧ n ≥ 1),
    transport := fun ctx a => decide (ctx = 6 ∧ a = memory),
    placed := fun region n size => decide (region = 21 ∧ n = 2 ∧ size = 40),
    execution := fun ctx c => decide (ctx = 6 ∧ c = pkg.costs) }

private def msgId (n : Fin (2^48)) : Basics.UUID := Basics.V7.pack ⟨n, 0, 7⟩

private def attrs : Basics.UAttributes :=
  { kind := .publish, id := some (msgId 10), source := some publisher,
    encoding := some formats.outer, ttl := 5 }

private def message (block : Block) : Envelope :=
  let raw := serialize block
  { attributes := attrs, metadataBytes := raw.size, payload := some raw }

private def sample (epoch counter : Nat) : Envelope :=
  message (sealBlock (header channel ⟨epoch, counter⟩ 2) [1, 7])

private def good := sample 42 0

private def offer (n actual : Nat) (e : Envelope := good) : Input :=
  .offer 8 e (some 15) ⟨actual, 1, n⟩

private def report (n actual recorded : Nat) : Input :=
  .report ⟨⟨actual, recorded⟩, 1, n⟩

private def installed (p : Package) (request : Option Mode) (check : Receiver p → Bool) : Bool :=
  match installChecked platform p p request 1 with
  | .error _ => false
  | .ok r => check r

/-- A late pull emission closes gap zero at 26. The actual arrival at tick 1 did
not move the monitor, and the 1051 service detects no miss. -/
theorem late_pull_service :
    let start : Receiver pkg := { instanceId := 1 }
    let queued := stepTimely pkg start (offer 0 1)
    let out := stepTimely pkg queued.next (report 0 1 26)
    let service := stepTimely pkg out.next (.observe (.service 1051))
    queued.next.monitor.serial = 0 ∧ out.next.monitor.serial = 1 ∧
    out.next.monitor.origin = 26 ∧ out.reporting = some ⟨true, false⟩ ∧
    service.next.monitor.visible.value = 0 := by
  decide

private def replacing : Package := { pkg with dropOldest := true }

private def newer := message (sealBlock (header channel ⟨42, 1⟩ 2) [1, 9])

-- A and B reach the queue in that order. Only their report order changes. Test both
-- policies with a take between emissions as well as with a take after both emissions.
private def reportPair (p : Package) (r : Receiver p) (reverse between : Bool) : Bool :=
  let a := stepTimely p r (offer 0 4)
  let b := stepTimely p a.next (offer 1 5 newer)
  let first := stepTimely p b.next (if reverse then report 1 5 5 else report 0 4 5)
  let take := Input.take 0 (some 15) false
  let mid := if between then (stepTimely p first.next take).next else first.next
  let second := stepTimely p mid (if reverse then report 0 4 6 else report 1 5 6)
  let taken := stepTimely p (if between then first.next else second.next) take
  let evict := p.dropOldest
  let kept := if evict then newer else good
  let loss := if evict then Loss.oldest else Loss.newest
  let repeatA := stepTimely p second.next (report 0 4 7)
  let repeatB := stepTimely p second.next (report 1 5 7)
  a.refusal.isNone && a.loss.isNone && a.next.binding.sample == some good &&
    a.next.binding.acquired == 1 && a.next.binding.released == 0 &&
    b.refusal.isNone && b.loss == some loss && b.next.losses loss == 1 &&
    b.next.binding.sample == some kept && b.next.binding.acquired == 2 &&
    b.next.binding.released == 1 && b.next.pendingReport 0 == some 4 &&
    b.next.pendingReport 1 == some 5 && a.reporting.isNone && b.reporting.isNone &&
    b.next.monitor == r.monitor && a.cost == 44 && b.cost == (if evict then 44 else 10) &&
    first.reporting == some ⟨false, false⟩ && first.next.monitor.serial == 1 &&
    first.next.monitor.origin == 5 && first.next.binding == b.next.binding &&
    second.reporting == some ⟨false, reverse⟩ && second.next.monitor.serial == 2 &&
    second.next.monitor.origin == 6 && second.next.binding == mid.binding &&
    second.next.binding.queued.isNone == between && second.next.losses loss == 1 &&
    second.next.pendingReport 0 == none && second.next.pendingReport 1 == none &&
    [first, second].all (fun out => out.loss.isNone && out.refusal.isNone && out.cost == 10) &&
    taken.delivered == some (if evict then 9 else 7) && taken.next.binding.released == 2 &&
    taken.next.binding.queued.isNone && taken.cost == 65 &&
    [repeatA, repeatB].all (fun out => out.refusal == some .staleReport &&
      out.next.monitor == second.next.monitor && out.next.binding == second.next.binding &&
      out.reporting.isNone && out.loss.isNone)

#guard installed pkg (some .locked) fun r =>
  [false, true].all fun rev => [false, true].all (reportPair pkg r rev)

#guard installed replacing (some .locked) fun r =>
  [false, true].all fun rev => [false, true].all (reportPair replacing r rev)

-- Fresh equal-tick credits for identical frames, reordered late emission, and latency edge.
#guard installed pkg (some .locked) fun r =>
  let q := (stepTimely pkg r (offer 0 1)).next
  let a := stepTimely pkg q (report 0 1 26)
  let timely := stepTimely pkg q (report 0 1 25)
  let service := stepTimely pkg a.next (.observe (.service 1051))
  let pair := runTimely pkg r [offer 0 5, offer 1 5, report 1 5 5, report 0 5 5]
  let before := runTimely pkg r [offer 0 4, offer 1 5, report 1 5 5]
  let late := stepTimely pkg before (report 0 4 30)
  a.refusal.isNone && a.reporting == some ⟨true, false⟩ && a.next.monitor.serial == 1 &&
    a.next.monitor.origin == 26 && service.next.monitor.visible.value == 0 &&
    timely.reporting == some ⟨false, false⟩ && timely.next.monitor.origin == 25 &&
    late.reporting == some ⟨true, true⟩ && late.next.monitor.origin == 30 &&
    pair.monitor.serial == 2 && pair.binding.acquired == 2 && pair.losses .newest == 1

-- Reject spurious, foreign, mistimed, mismatched and repeated evidence without spending
-- the original credit. A reversed boundary is invalid even before the first report.
#guard installed pkg (some .locked) fun r =>
  let q := (stepTimely pkg r (offer 0 5)).next
  let before := (stepTimely pkg q (offer 1 6)).next
  let first := (stepTimely pkg before (report 1 6 9)).next
  let past := stepTimely pkg first (report 0 5 8)
  let future := stepTimely pkg q (report 0 5 4)
  let reversed := stepTimely pkg q (offer 1 4)
  let foreign := stepTimely pkg q (.report ⟨⟨5, 6⟩, 2, 0⟩)
  let mismatch := stepTimely pkg q (report 0 4 6)
  let repeated := stepTimely pkg q (offer 0 5)
  let spurious := stepTimely pkg r (report 0 5 6)
  [past, future, reversed].all (fun x => x.refusal == some .arrivalReport &&
    x.next.pendingReport 0 == some 5 && x.loss.isNone) &&
    past.next.monitor == first.monitor && past.next.binding == first.binding &&
    (stepTimely pkg past.next (report 0 5 9)).next.monitor.serial == 2 &&
    [foreign, mismatch, repeated].all (fun x => x.refusal == some .staleReport &&
      x.next.pendingReport 0 == some 5 && x.next.monitor == q.monitor &&
      x.next.binding == q.binding && x.loss.isNone) &&
    spurious.refusal == some .staleReport && spurious.next.monitor == r.monitor &&
    reversed.next.binding == q.binding && future.next.monitor == q.monitor

-- A take may precede reporting. The empty queue cannot erase a pending credit on
-- reinstall. Even the same index and tick in the next installation require its own serial.
#guard installed pkg (some .locked) fun r =>
  let empty := runTimely pkg r [offer 0 4, .take 0 (some 16) false]
  let done := (stepTimely pkg empty (report 0 4 5)).next
  empty.binding.queued.isNone && empty.pendingReport 0 == some 4 &&
    (reinstall platform pkg pkg (some .locked) empty).isNone &&
    !(reinstallChecked platform pkg pkg (some .locked) empty).isOk &&
    (reinstall platform pkg pkg (some .locked) done).any fun fresh =>
      let q := (stepTimely pkg fresh (.offer 8 good none ⟨4, 2, 0⟩)).next
      let stale := stepTimely pkg q (report 0 4 6)
      let valid := stepTimely pkg stale.next (.report ⟨⟨4, 6⟩, 2, 0⟩)
      stale.refusal == some .staleReport && stale.next.monitor.serial == 0 &&
        valid.next.monitor.serial == 1 && valid.next.monitor.origin == 6

-- A push charges its source a second time at decode, including corruption refusals.
private def push : Package :=
  { pkg with timing := { timing with binding := .push, latency := 0 } }

/-- A source with 17 UTF-8 bytes and a 34-byte frame costs 65 ticks, or 48 if the
wall-clock expiry gate terminates before reading the authority. -/
theorem push_tariff :
    let state : Receiver push :=
      { instanceId := 1, binding := { queued := some (.validatedPush good), acquired := 1 } }
    (stepTimely push state (.take 0 (some 15) false)).cost = 65 ∧
    (stepTimely push state (.take 0 (some 16) false)).cost = 48 := by
  decide

#guard installed push (some .locked) fun r =>
  let q := (stepTimely push r (offer 0 1)).next
  let reportOnly := stepTimely push q (report 0 1 2)
  let taken := stepTimely push q (.take 0 (some 15) false)
  let oversized := { good with
    attributes.source := some { publisher with
      authorityName := String.ofList (List.replicate 65 'é') } }
  let forged := { q with binding.queued := some (.validatedPush oversized) }
  let early := stepTimely push forged (.take 0 (some 15) false)
  let work := (takePlan push q 0 (some 15) false).work
  let expired := stepTimely push q (.take 0 (some 16) false)
  let broken := { good with payload := some (Array.replicate 34 0) }
  let corrupt := (stepTimely push r (offer 0 1 broken)).next
  let rejected := stepTimely push corrupt (.take 0 (some 15) false)
  let changed := { good with attributes.source := some { publisher with authorityName := "x" } }
  q.monitor.serial == 1 && q.pendingReport 0 == none && reportOnly.next.monitor == q.monitor &&
    reportOnly.refusal == some .staleReport &&
    oversized.idBytes == 130 && early.refusal == some .oversized && early.cost == 12 &&
    early.admissionStages.isEmpty &&
    expectedId channel changed != expectedId channel good && good.idBytes == 17 &&
    taken.delivered == some 7 && taken.cost == 65 && work == ⟨2, 34, 17⟩ &&
    taken.admissionStages == [.ttl, .protection, .e2eDecode] &&
    expired.refusal == some .expired && expired.cost == 48 &&
    rejected.refusal == some .corrupt && rejected.cost == 65

-- FG25/FG26 through verified frames and real lock outcomes.
private def arrival (h : History) (i n : Nat) (busy : Bool := false) : Receipt :=
  receive { channel with increasing := false } h (sample i n) (some 15) busy

private def busyCase (n : Nat) (missing : Figure) (total : CumulativeFigure) : Bool :=
  let j := (arrival {} 1 0).history
  let first := (arrival j 2 1).history
  let lost := arrival first 2 n true
  let finish := fun h => (arrival (arrival h 2 3).history 2 5).history
  let adopted := finish lost.history
  let exact := some (Adoption.mk ⟨2, 5⟩ (.exact 5) (.exact 3))
  lost.error == some .busy && lost.history.ref == first.ref &&
    lost.history.evidence.seen == first.evidence.seen &&
    adopted.adoption == some ⟨⟨2, 5⟩, .exact 5, missing⟩ &&
    adopted.neverArrived == total && (finish first).adoption == exact &&
    (finish (arrival first 2 1).history).adoption == exact

#guard busyCase 1 (.exact 3) { value := 3 }

#guard busyCase 2 .unknown { incomplete := true }

-- The diagnostic extension cannot silently enable a second publisher.
#guard
  let more := { publisherRelation channel with
    sender := rawSource { publisher with instanceId := 2 } }
  let two := { channel with additionalSenders := [more] }
  match checkChannel two with
  | .error .extraPublishers => !channelReady two
  | _ => false

-- Reverse two empty-authority sources. Preserve both names for a shared failure, only
-- the offending name and exact tag for a single relation, even when its role is "receiver".
private def issueCase (a b : Basics.Id16) (shared : Bool) : Bool :=
  let localSource := fun n => { publisher with authorityName := "", instanceId := n }
  let one := { channel with
    source := localSource a, locality := .named "publisher.example",
    peer := .named "publisher.example", peerConfigured := .name "publisher.example",
    receiverConfigured := if shared then .unconfigured else .name "publisher.example" }
  let two := { publisherRelation one with
    role := "receiver", sender := rawSource (localSource b),
    configured := .unconfigured }
  let p := { pkg with channel := { one with additionalSenders := [two] } }
  match checkChannel p.channel, installChecked platform p p (some .locked) 1 with
  | .error (.receivingPlanRefused x), .error (.channelRefused (.receivingPlanRefused y)) =>
    x == y && x.receivingRole == "protected-topic-receiver" && x.problem == .authorityMismatch &&
      if shared then x.origin == .receiver && x.sendingRole.isNone &&
        x.affectedSenders == [rawSource one.source, two.sender]
      else x.origin == .senderRelation "receiver" && x.sendingRole == some "receiver" &&
        x.affectedSenders == [two.sender] && x.sender == some two.sender
  | _, _ => false

#guard issueCase 1 2 true && issueCase 2 1 true && issueCase 1 2 false

end ReceiverChecks

end Safety

end UPProtocol
