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

private def qos : QoS :=
  { depth := 1, priority := .cs4, reliable := true, dropOldest := false, timing := some timing }

private def parts : List Source := [.package 7 2, .part 8 3]

private def route : Route :=
  { routeId := 12, key := 19, requested := qos, offered := qos, finite := some (.response 182),
    responseBound := some 182, assurance := some .asilB, assessed := some .asilB,
    budget := some budget.routeLimit, sources := parts, fact := none, contexts := [6],
    timingSupport := { phases := .given [1], reset := .given (.scope 3),
                       faults := .given [5, 7], configuration := .given (.package 7 2),
                       record := .given (.part 8 3, .established) },
    endingSources := ⟨some (some (.declared 1)), none⟩, endingContext := some (1, .eligible),
    assuranceSupport := { configuration := .given (.package 7 2),
                          record := .given (.package 7 2, .established) } }

private def setup : Setup :=
  { mode := .locked, routes := [route],
    evidence := { declared := parts, graph := some parts, members := some parts, asil := true,
                  packages := [{ id := 7, revision := 2, authority := some .supported }],
                  level := some .b,
                  certificates := [⟨12, .timing (.response 182), route.timingSupport, [6]⟩,
                    ⟨12, .timing (.detection 1084), route.timingSupport, [6]⟩,
                    ⟨12, .assurance .asilB, route.assuranceSupport, [6]⟩],
                  compatibility := [.package 7 2],
                  compatRecords := [{ package := .package 7 2, releaser := .supported,
                                      components := [.part 8 3], contexts := [6] }] },
    capacity := 4096, provider := 4, contract := .package 7 2,
    reachability := [⟨.route 12, .acquire, 77, [1], [1]⟩],
    operations := [⟨.package 7 2, .supported, .part 8 3, .route 12, .acquire, 77, 1⟩],
    utcNs := some 0, releaseDay := 0, check := ⟨4, .package 7 2, true⟩, placed := true }

private def inventory : Inventory :=
  { baseline := [⟨1, 9⟩], compiled := [⟨1, 9⟩], released := [⟨1, 9⟩],
    buildReviews := [], releaseReviews := [] }

private def image : Image :=
  { revision := 14, element := inventory, wire := inventory, binding := inventory,
    linked := parts, locked := true, embedded := true, abort := true, overflowChecks := true,
    testConfigured := false, testLinked := false }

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
  { id := 7, revision := 2, provider := 4, epoch := 42, writer := 8, context := 6, image,
    records := setup.evidence,
    channel, route, timing, budget, slots := 2, graph, memory,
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

private def installed (p : Package) (s : Setup) (check : Receiver p → Bool) : Bool :=
  match installChecked platform p p s 1 with
  | .error _ => false
  | .ok r => check r

private def refused (p : Package) (s : Setup) : Bool :=
  !(installChecked platform p p s 1).isOk && (install platform p p s 1).isNone

/-- A late pull emission closes gap zero at 26. The actual arrival at tick 1 did
not move the monitor, and the 1051 service detects no miss. -/
theorem late_pull_service :
    let start : Receiver pkg := { instanceId := 1 }
    let queued := step pkg start (offer 0 1)
    let out := step pkg queued.next (report 0 1 26)
    let service := step pkg out.next (.observe (.service 1051))
    queued.next.monitor.serial = 0 ∧ out.next.monitor.serial = 1 ∧
    out.next.monitor.origin = 26 ∧ out.reporting = some ⟨true, false⟩ ∧
    service.next.monitor.visible.value = 0 := by
  decide

private def replacing : Package :=
  let q := { qos with dropOldest := true }
  { pkg with route := { route with requested := q, offered := q } }

private def newer := message (sealBlock (header channel ⟨42, 1⟩ 2) [1, 9])

-- A and B reach the queue in that order. Only their report order changes. Test both
-- policies with a take between emissions as well as with a take after both emissions.
private def reportPair (p : Package) (r : Receiver p) (reverse between : Bool) : Bool :=
  let a := step p r (offer 0 4)
  let b := step p a.next (offer 1 5 newer)
  let first := step p b.next (if reverse then report 1 5 5 else report 0 4 5)
  let take := Input.take 0 (some 15) false
  let mid := if between then (step p first.next take).next else first.next
  let second := step p mid (if reverse then report 0 4 6 else report 1 5 6)
  let taken := step p (if between then first.next else second.next) take
  let evict := p.route.requested.dropOldest
  let kept := if evict then newer else good
  let loss := if evict then Loss.oldest else Loss.newest
  let repeatA := step p second.next (report 0 4 7)
  let repeatB := step p second.next (report 1 5 7)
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

#guard installed pkg setup fun r =>
  [false, true].all fun rev => [false, true].all (reportPair pkg r rev)

#guard installed replacing { setup with routes := [replacing.route] } fun r =>
  [false, true].all fun rev => [false, true].all (reportPair replacing r rev)

-- Fresh equal-tick credits for identical frames, reordered late emission, and latency edge.
#guard installed pkg setup fun r =>
  let q := (step pkg r (offer 0 1)).next
  let a := step pkg q (report 0 1 26)
  let timely := step pkg q (report 0 1 25)
  let service := step pkg a.next (.observe (.service 1051))
  let pair := run pkg r [offer 0 5, offer 1 5, report 1 5 5, report 0 5 5]
  let before := run pkg r [offer 0 4, offer 1 5, report 1 5 5]
  let late := step pkg before (report 0 4 30)
  a.refusal.isNone && a.reporting == some ⟨true, false⟩ && a.next.monitor.serial == 1 &&
    a.next.monitor.origin == 26 && service.next.monitor.visible.value == 0 &&
    timely.reporting == some ⟨false, false⟩ && timely.next.monitor.origin == 25 &&
    late.reporting == some ⟨true, true⟩ && late.next.monitor.origin == 30 &&
    pair.monitor.serial == 2 && pair.binding.acquired == 2 && pair.losses .newest == 1

-- Reject spurious, foreign, mistimed, mismatched and repeated evidence without spending
-- the original credit. A reversed boundary is invalid even before the first report.
#guard installed pkg setup fun r =>
  let q := (step pkg r (offer 0 5)).next
  let before := (step pkg q (offer 1 6)).next
  let first := (step pkg before (report 1 6 9)).next
  let past := step pkg first (report 0 5 8)
  let future := step pkg q (report 0 5 4)
  let reversed := step pkg q (offer 1 4)
  let foreign := step pkg q (.report ⟨⟨5, 6⟩, 2, 0⟩)
  let mismatch := step pkg q (report 0 4 6)
  let repeated := step pkg q (offer 0 5)
  let spurious := step pkg r (report 0 5 6)
  [past, future, reversed].all (fun x => x.refusal == some .arrivalReport &&
    x.next.pendingReport 0 == some 5 && x.loss.isNone) &&
    past.next.monitor == first.monitor && past.next.binding == first.binding &&
    (step pkg past.next (report 0 5 9)).next.monitor.serial == 2 &&
    [foreign, mismatch, repeated].all (fun x => x.refusal == some .staleReport &&
      x.next.pendingReport 0 == some 5 && x.next.monitor == q.monitor &&
      x.next.binding == q.binding && x.loss.isNone) &&
    spurious.refusal == some .staleReport && spurious.next.monitor == r.monitor &&
    reversed.next.binding == q.binding && future.next.monitor == q.monitor

-- A take may precede reporting. The empty queue cannot erase a pending credit on
-- reinstall. Even the same index and tick in the next installation require its own serial.
#guard installed pkg setup fun r =>
  let empty := run pkg r [offer 0 4, .take 0 (some 16) false]
  let done := (step pkg empty (report 0 4 5)).next
  empty.binding.queued.isNone && empty.pendingReport 0 == some 4 &&
    (reinstall platform pkg pkg setup empty).isNone &&
    !(reinstallChecked platform pkg pkg setup empty).isOk &&
    (reinstall platform pkg pkg setup done).any fun fresh =>
      let q := (step pkg fresh (.offer 8 good none ⟨4, 2, 0⟩)).next
      let stale := step pkg q (report 0 4 6)
      let valid := step pkg stale.next (.report ⟨⟨4, 6⟩, 2, 0⟩)
      stale.refusal == some .staleReport && stale.next.monitor.serial == 0 &&
        valid.next.monitor.serial == 1 && valid.next.monitor.origin == 6

-- An independent eligible path enables actual ownership. A setup omission cannot be
-- filled from the reporting record. Off skips storage, but still checks the core refusal.
private def pathCase (m : Mode) : Bool :=
  let p := { pkg with image.locked := m == .locked }
  let cfg := { setup with mode := m }
  let bad := { p with route.endingSources := ⟨some none, some (some (.declared 2))⟩ }
  let absent := { cfg with routes := [bad.route] }
  let noValues := { bad with route.ownedValues := false }
  let ordinary := { cfg with routes := [noValues.route] }
  let prep := prepare absent
  let goodReport := (prepare cfg).stored
  let stored :=
    if m == .off then goodReport.isNone && prep.stored.isNone
    else goodReport.any (fun rep => rep.endingPaths == [(12, .given (.declared 1))]) &&
      prep.stored.any fun rep => rep.endingPaths == [(12, .absent .undeclared)] &&
        rep.findings.any (·.rule == "req~ssr-strict-rule-ending-path~2")
  let named :=
    if m == .enforce || m == .locked then
      prep.errors.any fun
        | (.route 12, .policy f) => f.rule == "req~ssr-strict-rule-ending-path~2"
        | _ => false
    else prep.errors.contains (.route 12, .endingPath 12 19)
  stored && named && (install platform p p cfg 1).isSome && (installed p cfg fun r =>
    let take := step p (run p r [offer 0 1, report 0 1 2]) (.take 0 (some 15) false)
    let cell := take.next.cells 0
    take.delivered == some 7 && cell.stage == .held && cell.owner == .element &&
      cell.bytes == [7] && cell.issued == 1 && take.cost == 65) &&
    refused bad absent && prep.builds.any (·.error == some (.endingPath 12 19)) &&
    (reportFor ordinary).endingPaths == [(12, .given .inapplicable)] &&
    (prepare ordinary).errors.isEmpty && refused noValues ordinary

#guard [Mode.off, .report, .enforce, .locked].all pathCase

#guard
  let reportOnly := { pkg with route.endingSources := ⟨none, some (some (.declared 1))⟩ }
  let cfg := { setup with routes := [reportOnly.route] }
  reportOnly.route.endingPath == .given (.declared 1) && refused reportOnly cfg &&
    [ExecContext.nativeWork, .nativeCaused, .nativeShared].all fun ctx =>
      let p := { pkg with route.endingContext := some (1, ctx) }
      refused p { setup with routes := [p.route] }

/-- Reporting fallback may supply a value but cannot authorize execution. -/
theorem report_only_rejected :
    let p := { pkg with route.endingSources := ⟨none, some (some (.declared 1))⟩ }
    let cfg := { setup with routes := [p.route] }
    p.route.endingPath = .given (.declared 1) ∧ install platform p p cfg 1 = none ∧
    (installChecked platform p p cfg 1).isOk = false := by
  intro p cfg
  exact ⟨rfl, install_requires_ending platform p p cfg 1 (Or.inr rfl)⟩

-- A required claim is bound to the actual message, each transitive operation and
-- the releaser. A matching compatibility record alone is insufficient.
private def claim : GuaranteeDecl :=
  { scope := .route 12, guarantee := .acquire, kind := some .routeScoped,
    required := true, message := some 77, state := .established,
    configuration := some (.package 7 2), evidence := some (.part 8 3),
    covered := some [1], closure := some [1, 2], contexts := some [6], phases := some [1],
    domain := some .notApplicable, causes := some .notApplicable }

#guard
  let cfg := { setup with
    guarantees := [claim], reachability := [⟨.route 12, .acquire, 77, [1], [1, 2]⟩],
    operations := setup.operations ++
      [⟨.package 7 2, .supported, .part 8 3, .route 12, .acquire, 77, 2⟩] }
  installed pkg cfg (fun _ => true) && refused pkg { cfg with operations := setup.operations } &&
    refused pkg { cfg with guarantees := [{ claim with message := some 78 }] } &&
    refused pkg { cfg with operations := cfg.operations.map fun op =>
      { op with releaser := .extension "other" } } &&
    refused pkg { cfg with operations := cfg.operations.map fun op =>
      { op with record := .part 8 4 } }

-- The endpoint budget counts its own ticks. Strict peer comparison uses nanoseconds.
#guard
  let peer := fun j =>
    let t := { timing with
      clock.nsPerTick := 2, deadline := 512, resolution := 1,
      publication := some j }
    let q := { qos with timing := some t }
    { route with key := 20, requested := q, offered := q, budget := some 567 }
  let equal := peer 6
  let over := peer 7
  routeBudget [route, equal] 12 == some 1134 && routeBudget [over, route] 12 == some 1134 &&
    [ [route, equal], [equal, route] ].all (fun rs => (failingEndpoints rs 12 1134).isEmpty) &&
    [ [route, over], [over, route] ].all fun rs =>
      (failingEndpoints rs 12 1134).map (·.key) == [20]

-- A push charges its source a second time at decode, including corruption refusals.
private def push : Package :=
  let t := { timing with binding := .push, latency := 0 }
  let q := { qos with timing := some t }
  { pkg with timing := t, route := { route with requested := q, offered := q } }

/-- A source with 17 UTF-8 bytes and a 34-byte frame costs 65 ticks, or 48 if the
wall-clock expiry gate terminates before reading the authority. -/
theorem push_tariff :
    let state : Receiver push :=
      { instanceId := 1, binding := { queued := some (.validatedPush good), acquired := 1 } }
    (step push state (.take 0 (some 15) false)).cost = 65 ∧
    (step push state (.take 0 (some 16) false)).cost = 48 := by
  decide

#guard installed push { setup with routes := [push.route] } fun r =>
  let q := (step push r (offer 0 1)).next
  let reportOnly := step push q (report 0 1 2)
  let taken := step push q (.take 0 (some 15) false)
  let oversized := { good with
    attributes.source := some { publisher with
      authorityName := String.ofList (List.replicate 65 'é') } }
  let forged := { q with binding.queued := some (.validatedPush oversized) }
  let early := step push forged (.take 0 (some 15) false)
  let work := (takePlan push q 0 (some 15) false).work
  let expired := step push q (.take 0 (some 16) false)
  let broken := { good with payload := some (Array.replicate 34 0) }
  let corrupt := (step push r (offer 0 1 broken)).next
  let rejected := step push corrupt (.take 0 (some 15) false)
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
  match checkChannel p.channel, installChecked platform p p setup 1 with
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
