import UPProtocol.Spec.Safety

/-!
# Executable safety walkthrough

## Main definitions
Named fixtures cover an installed receiver, policy faults, silence, replay and cleanup.

## Main theorems
See `UPProtocol.Thm.Safety` for the corresponding general proofs.

## up-spec References
* safety/profiles/up-rust-asil-b/asil-path-and-packages.adoc
  `req~ssr-element-configurations~1`
* safety/requirements/up-rust/up-l1/peers/faulty-peer-model.adoc `req~ssr-peer-fault-model~1`
* safety/requirements/up-rust/up-l1/runtime/bounded-work-and-waits.adoc
  `req~ssr-bound-work-peer-independent~1`, `req~ssr-no-drain-until-silent~1`
* safety/elements/up-rust/assumptions-of-use/timing-budgets-and-fit.adoc
  `aou~seooc-deployment-within-timing-package~1`
* up-l1/wires/e2e/replay-window.adoc `req~wire-e2e-window-judges-frame~1`
  `req~wire-e2e-window-late-bit-set~1`, `req~wire-e2e-reference-change-lost~1`
* up-l1/wires/e2e/incarnations-and-resync.adoc `req~wire-e2e-run-extended~1`
  `req~wire-e2e-other-restart-cost~1`, `req~wire-e2e-receiver-at-most-one-retired~1`
* safety/requirements/up-rust/up-l1/wires/e2e/diagnostic-figures.adoc
  `req~ssr-e2e-figures-saturating~1`, `req~ssr-e2e-gap-counted-at-once~1`
-/

namespace UPProtocol.Safety

namespace Examples

/-! ## One dedicated Publish endpoint and a versioned configuration -/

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
  { key := 19, requested := qos, offered := qos, finite := some (.response 54),
    responseBound := some 54, assurance := some .asilB, assessed := some .asilB,
    budget := some budget.routeLimit, sources := parts, fact := none }

private def setup : Setup :=
  { mode := .locked, routes := [route], evidence := { declared := parts },
    capacity := 16, provider := 4, readable := true, checked := true, placed := true }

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

private def publisher : Uri :=
  { authority := "publisher.example", typeId := 0x1234, instanceId := 1,
    major := 1, resource := 0x8001 }

-- Frozen Data-ID vector ID01. Supply the published tuple independently of the constructor.
private def id01 : List UInt8 :=
  [85, 80, 45, 69, 50, 69, 45, 68, 65, 84, 65, 45, 73, 68, 0, 1, 1, 17, 112,
   117, 98, 108, 105, 115, 104, 101, 114, 46, 101, 120, 97, 109, 112, 108, 101,
   18, 52, 0, 1, 1, 128, 1, 128, 1, 0]

private def channel : Channel :=
  { source := publisher, resource := 0x8001, locality := some "publisher.example",
    derivation := ⟨id01, 0x75B13AE9⟩, maxInner := 8, encoding := 1,
    increasing := true, limit := 2 }

private def pkg : Package :=
  { id := 7, revision := 2, epoch := 42, writer := 8, context := 6, image,
    records := setup.evidence,
    channel, route, timing, budget, slots := 2, graph, memory,
    costs := { dispatch := 4, fixed := 6, slot := 2, perByte := 1 } }

private def platform : Boundaries :=
  { basics := fun uri => decide (uri = publisher),
    transport := fun ctx a => decide (ctx = 6 ∧ a = memory),
    wires := fun input => if input = id01 then 0x75B13AE9 else 0,
    placed := fun region n size => decide (region = 21 ∧ n = 2 ∧ size = 40),
    execution := fun ctx c => decide (ctx = 6 ∧ c = pkg.costs) }

#guard tuple channel publisher = id01
#guard worst pkg = 54
#guard servicesReady graph
#guard coversSlots graph 2
#guard !(coversSlots graph 3)
#guard !(imageMode image .report)
#guard install platform pkg pkg setup |>.isSome
#guard (install platform pkg { pkg with slots := 3 } setup).isNone
#guard (install platform pkg { pkg with epoch := 43 } setup).isNone
#guard !(qualified { pkg with costs := ⟨0, 0, 0, 0⟩ } setup)
#guard !(channelReady { channel with maxInner := 2^32 - 31 })
#guard channelReady { channel with maxInner := 2^32 - 33 }
#guard !(access { memory with readerRegion := 22 } 8)
#guard !(access { memory with immutable := false } 8)
#guard !(access { memory with protectedCopy := false, writer := none } 8)
#guard !(servicesReady { graph with paths := [] })
#guard !(servicesReady { graph with named := [] })
#guard !(servicesReady { graph with edges := graph.edges ++ [(76, 60)] })
#guard !(servicesReady { graph with edges := graph.edges ++ [(76, 32)] })

/-! ## Mandatory admission and four-state policy -/

private def modes : List Mode := [.off, .report, .enforce, .locked]

private def badTiming : Timing :=
  { timing with latency := 1025, publication := some 1 }

private def badBudget : Budget :=
  { period := 1024, jitter := 0, readDelay := 0, reaction := 0, routeLimit := 3077,
    ftti := 3077 }

private def badRoute : Route :=
  let bad := { qos with timing := some badTiming }
  { route with requested := bad, offered := bad, budget := some 3077 }

private def badPackage : Package :=
  { pkg with timing := badTiming, budget := badBudget, route := badRoute }

#guard reactionFits badTiming badBudget
#guard modes.all fun m =>
  decide ((buildRoute m badRoute setup.evidence).error = some (.deadline .belowLatency))
#guard modes.all fun m =>
  let actual := { badPackage with image := { image with locked := decide (m = .locked) } }
  let attempt := { setup with routes := [badRoute], mode := m }
  qualified actual attempt && (install platform actual actual attempt).isNone
#guard deadlineError { timing with deadline := 1000 } = some .tooShort
#guard deadlineError { timing with resolution := 0 } = some .resolution
#guard deadlineError { timing with binding := .push } = some .pushLatency
#guard deadlineError { timing with binding := .pull false } = some .noReports
#guard deadlineError { timing with clock := ⟨2, 65535⟩, deadline := 1000 } = none
#guard modes.all fun m =>
  (buildRoute m { route with responseBound := none } setup.evidence).error.isSome
#guard (buildRoute .report { route with budget := some 1 } setup.evidence).error.isNone
#guard (buildRoute .enforce { route with budget := some 1 } setup.evidence).error.isSome
#guard (buildRoute .off { route with assessed := none } setup.evidence).error.isSome
#guard ordinary { route with
  finite := none, responseBound := none, assurance := none, assessed := none } = none

private def deviation : Issue :=
  { source := .part 8 3, id := 42, revision := 2, qualifier := some 5, failure := false }

private def ack : Ack :=
  { source := .part 8 3, id := 42, revision := 2, reference := "review-12",
    approver := "reviewer", date := "2026-12-12" }

private def strict : Evidence :=
  { setup.evidence with issues := [deviation], acks := [{ ack with revision := 1 }, ack] }

#guard (prepare { setup with evidence := strict }).errors.isEmpty
#guard (prepare { setup with evidence := { strict with acks := [] } }).report.isSome
#guard (prepare { setup with evidence := { strict with acks := [] } }).errors.length = 1
#guard (prepare { setup with mode := .off, evidence := strict }).report.isNone
#guard (prepare { setup with capacity := 0 }).written = false
#guard !(normalized [route, route] strict)
#guard !(normalized [route] { strict with issues := [deviation, deviation] })
#guard current deviation { ack with reference := "" } = false
#guard (ackRows [route] strict).map (·.2.1) = [false, true]
#guard reached route { deviation with failure := true }
#guard !(reached { route with fact := some 6 } { deviation with failure := true })
#guard (finding 19 [ack] { deviation with failure := true }).severity = .forbidden
#guard (selectMode true (some .enforce)).isNone
#guard (selectMode true none).isSome
#guard (advance (.init 1) (.enter 1 { setup with readable := false })).2 = some .clocks
#guard (buildRoute .off { route with finite := some (.detection 1083) } strict).error =
  some (.timing (.detection 1083))
#guard (buildRoute .locked { route with finite := some (.detection 1084) } strict).error = none
#guard (transition .locked { strict with graph := [⟨.part 8 3, 2, [1], true, false⟩] }).length = 1
#guard buildGate { image with embedded := false, abort := false }
#guard !(releaseGate { image with embedded := false, abort := false } parts)
#guard !(releaseGate { image with wire := { inventory with released := [⟨1, 10⟩] } } parts)
#guard reviewed [⟨1, 9⟩] [⟨1, 10⟩] [(some ⟨1, 9⟩, some ⟨1, 10⟩)]
#guard !(reviewed [⟨1, 9⟩] [] [])
#guard !(reviewed [] [⟨1, 9⟩] [])

private def refused : Setup := { setup with checked := false }

#guard advance (.init 1) (.enter 1 refused) = (.init 2, some .providerFailed)
#guard advance (.init 2) (.enter 1 setup) = (.init 2, some .consumed)
#guard advance (.init 2) (.enter 2 setup) = (.running [route], none)
#guard (advance (.running [route]) (.enter 3 setup)).2 = some .runtime
#guard (advance (.safeStop [route]) .traffic).2 = some .stopped
#guard enterGroup [(.init 1, .enter 1 setup), (.init 1, .enter 1 refused)] =
  [.running [route], .init 2]
#guard restartGroup [.running [route], .safeStop [route]] 5 = [.init 5, .init 5]

/-! ## Silence, real arrivals, suspension and the watchdog -/

private def first : Monitor := enterMonitor 0
private def check (m : Monitor) (atTick : Nat) (early : Bool) : Monitor :=
  monitorStep timing 2 m atTick (.check m.serial early)

private def credited : Monitor := check first 1049 true
private def nextGap : Monitor := monitorStep timing 2 credited 1060 (.arrival 1040 false)
private def noJ : Timing := { timing with publication := none }

#guard timing.detection = some 1084
#guard reactionFits timing budget
#guard !(reactionFits timing { budget with routeLimit := 1133 })
#guard noJ.detection = none
#guard (monitorStep noJ 2 first 1051 (.check 0 false)).count.value = 1
#guard (check first 1048 true).count.value = 0
#guard (check first 1050 false).count.value = 0
#guard (check first 1051 false).count.value = 1
#guard (check credited 1052 true).count.value = 1
#guard nextGap.serial = 1
#guard (monitorStep timing 2 nextGap 2300 (.check 0 false)).count.value = 1
#guard (check nextGap 2300 false).count = ⟨2, true⟩
#guard (monitorStep timing 2 first 500 .hint).origin = 0
#guard (monitorStep timing 2 first 1051 (.arrival 1050 false)).visible.value = 1
#guard (serve timing 2 first ⟨1051, 1060, 1080, 1110⟩).reacted = some 1110
#guard (serve timing 2 first ⟨500, 510, 530, 560⟩).reacted = none
#guard recordedGap ⟨0, 24⟩ ⟨1, 1⟩ = none
#guard lateReport timing ⟨10, 35⟩
#guard watchdogReady 1 ⟨2^28 - 1, 2^22 - 1⟩
#guard !(watchdogReady 1 ⟨2^28, 0⟩)
#guard !(watchdogReady 1 ⟨0, 2^22⟩)
#guard reuses [(1, .call 0), (3, .call 0), (4, .peer 0)] (.call 0) 1 4 = 1
#guard (supervise 10 10 ⟨1, 0, false⟩ (.access 1)).2
#guard !(supervise 10 11 ⟨1, 0, false⟩ (.access 1)).2
#guard !(supervise 10 12 ⟨1, 11, true⟩ (.access 1)).2
#guard (supervise 10 12 ⟨1, 11, true⟩ .restart).1.epoch = 2

/-! ## Protected serialized samples -/

private def message (block : Block) : Envelope :=
  let raw := serialize block
  { kind := .publish, source := publisher, sink := none, encoding := 1, idTimeMs := 10,
    ttlMs := 5, metadataBytes := raw.size, outer := raw }

private def frame (n : Nat) (bytes : List UInt8) : Block :=
  sealBlock (header channel ⟨42, n⟩ bytes.length) bytes

private def good : Envelope := message (frame 0 [1, 7])

private def corrupt : Envelope :=
  message { frame 0 [1, 7] with payload := [1, 8] }

private def takeNow (e : Envelope) (h : History := {}) : Receipt :=
  receive channel h e (some 15) false

private def wrongSource : Envelope :=
  { good with source := { publisher with authority := "" } }

#guard crc [49, 50, 51, 52, 53, 54, 55, 56, 57] = 0x995dc9bbdf1939fa
#guard crc [0, 0, 0, 0] = 0xf4a586351e1b9f4b
#guard crc [242, 1, 131] = 0x319c27668164f1c6
#guard crc [15, 170, 0, 85] = 0x54c5d0f7667c1575
#guard crc [0, 255, 85, 17] = 0xa63822be7e0704e6
#guard crc [51, 34, 85, 170, 187, 204, 221, 238, 255] = 0x701eceb219a8e5d5
#guard crc [146, 107, 85] = 0x5faa96a9b59f3e4e
#guard crc [255, 255, 255, 255] = 0xffffffff00000000

private def cs01 : Block :=
  sealBlock [117, 177, 58, 233, 0, 0, 0, 39, 0, 1, 2, 3, 4, 5,
    1, 2, 3, 4, 5, 6, 7, 8, 9, 10] [8, 1, 18, 3, 97, 98, 99]

#guard cs01.tag = 0x2d9201a6615b93c0
#guard parseBlock (serialize cs01) = some cs01
#guard (encode channel 42 (.ready 0) [1, 7] false false).block = some (frame 0 [1, 7])
#guard (encode channel 42 (.ready 0) [1, 7] true false).sender = .ready 0
#guard (encode channel 42 (.ready 5) [1, 7] false true).sender = .ready 6
#guard (encode channel 42 (.ready (2^48 - 1)) [] false false).sender = .exhausted
#guard (encode channel 42 .exhausted [] false false).error = some .exhausted
#guard (takeNow good).value = some 7
#guard (takeNow (message (frame 0 []))).value = some 0
#guard (takeNow { good with outer := #[], metadataBytes := 0 }).error = some .corrupt
#guard (receive channel {} wrongSource none false).error = some .undeclaredSource
#guard (receive channel {} { good with kind := .request } none false).error = some .metadata
#guard (receive channel {} good (some 16) false).error = some .expired
#guard (receive channel {} good none false).error = some .clock
#guard (receive channel {} { good with ttlMs := 0 } none false).value = some 7
#guard (takeNow { good with encoding := 3 }).error = some .metadata
#guard (takeNow corrupt).error = some .corrupt
#guard (takeNow (message (frame 0 [1, 8]))).value = some 8
#guard (takeNow { good with source := { publisher with major := 2 } }).error = some .mismatch
#guard (receive channel {} good (some 15) true).history.refused .busy = 1
#guard (takeNow good (takeNow good).history).error = some .duplicate

private def malformed : Receipt := takeNow (message (frame 0 [7]))

#guard malformed.error = some .inner
#guard (takeNow good malformed.history).error = some .duplicate
#guard (takeNow (message (frame 1 [1, 9])) malformed.history).value = some 9

/-! ## Replay diagnostics and resynchronization -/

private def atFour : History := (takeNow (message (frame 4 []))).history
private def skipped : History := (takeNow (message (frame 6 [])) atFour).history
private def late : Receipt := takeNow (message (frame 5 [])) skipped

#guard pending skipped = 1
#guard skipped.joinedAt = some ⟨42, 4⟩
#guard skipped.neverArrived = some 4
#guard (takeNow good (receive channel {} good (some 15) true).history).history.neverArrived = none
#guard skipped.gaps = 1
#guard skipped.lost = 0
#guard skipped.ref.map (·.window.holes) = some [5]
#guard late.error = some .late
#guard late.history.late = 1
#guard (takeNow (message (frame 5 [])) late.history).error = some .duplicate
#guard (takeNow (message (frame 69 [])) skipped).history.lost = 1
#guard (takeNow (message (frame 69 [])) late.history).history.lost = 0
#guard (judgeWindow ⟨5, 100, []⟩ 4).refusal = some .belowFloor
#guard (judgeWindow ⟨5, 100, []⟩ 5).refusal = some .outside
#guard saturating (2^32 - 1) 1 = 2^32 - 1
#guard recovery [0, 1, 2] = [some .stale, some .stale, none]
#guard recovery [1, 0, 2] = [some .stale, some .stale, some .stale]
#guard recovery [0, 2, 1, 3] = [some .stale, some .stale, some .stale, none]
#guard (replay true 2 skipped.ref ⟨43, 0⟩).change = .restart
#guard (replay true 2 skipped.ref ⟨43, 0⟩).lost = 1

/-! ## Installed mixed traffic and autonomous cleanup -/

private def traffic : List Input :=
  [.offer 4 good, .offer 8 corrupt, .take 0 (some 15) false,
   .offer 8 good, .offer 8 corrupt, .take 0 (some 15) false]

private def active : Receiver pkg := run pkg {} traffic
private def held : Cell := active.cells 0
private def ticket : Token := token (poolId pkg) 0 held
private def returning : Receiver pkg := run pkg active [.submit ticket, .service 0]
private def done : Receiver pkg := run pkg returning [.complete ticket .returned]

#guard (install platform pkg pkg setup).any fun r =>
  decide (((run pkg r traffic).cells 0).bytes = [7])
#guard active.routeErrors .excluded = 1
#guard active.routeErrors .corrupt = 1
#guard active.discarded = 1
#guard held.stage = .held
#guard (step pkg active (.take 0 none false)).refusal = some .pressure
#guard (step pkg active (.offer 8 wrongSource)).cost = 10
#guard (step pkg active (.offer 8 (message (frame 1 (List.replicate 9 0))))).cost = 10
#guard (step pkg active (.submit ticket)).cost = 12
#guard ((step pkg active (.forget ticket)).next.cells 0).stage = .forgotten
#guard (step pkg returning (.complete ticket .blocked)).status = some .waiting
#guard (step pkg returning (.complete ticket .incomplete)).status = some .waiting
#guard (step pkg returning (.complete ticket .panic)).status = some .failed
#guard (step pkg returning (.complete ticket .reentry)).status = some .rejected
#guard (done.cells 0).stage = .free
#guard (done.cells 0).elementCredits = 1
#guard (done.cells 0).bindingCredits = 1
#guard (step pkg done (.complete ticket .returned)).status = some .rejected
#guard (buildRoute .off { route with recovery := some 5 } strict).error = some (.recovery 5)
#guard (buildRoute .off { route with throughput := some 1 } strict).error = some (.throughput 1)
#guard !(supportedRelease none none (some 1))
#guard !(supportedRelease (some 1) none none)

private def twin : Pool := fun _ => returning.cells 0

#guard (updatePool (poolId pkg) 2 twin 1 (.confirm ticket .returned)).2 = .rejected
#guard (updatePool (poolId pkg) 2 twin 0 (.confirm ticket .returned)).2 = .restored
#guard (step pkg returning (.complete { ticket with generation := 0 } .returned)).status =
  some .rejected

-- Independently exercise binding-owned credit and a blocked dispatch in the same pool.
private def bindingTrace : List (Nat × Command) :=
  let t : Token := { pool := poolId pkg, index := 1, owner := .binding, generation := 1 }
  [(1, .acquire .binding [9]), (1, .submit t), (1, .dispatch),
   (1, .confirm t .blocked), (1, .confirm t .returned), (1, .confirm t .returned)]

private def released : Cell := runPool (poolId pkg) 2 (fun _ => {}) bindingTrace 1

#guard released.stage = .free
#guard released.physical = 1
#guard released.bindingCredits = 1
#guard released.elementCredits = 1
#guard released.issued = 1

end Examples

end UPProtocol.Safety
