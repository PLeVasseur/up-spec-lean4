import Lean
import UPProtocol.Spec.Safety
import UPProtocol.Spec.Wires.Window
import UPProtocol.Thm.Safety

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
  { routeId := 12, key := 19, requested := qos, offered := qos, finite := some (.response 54),
    responseBound := some 54, assurance := some .asilB, assessed := some .asilB,
    budget := some budget.routeLimit, sources := parts, fact := none,
    timingSupport := { phases := some [1], reset := some 3, faults := some [5, 7],
                       configuration := some (.package 7 2),
                       record := some (.part 8 3, .established) },
    assuranceSupport := { record := some (.package 7 2, .established) } }

private def setup : Setup :=
  { mode := .locked, routes := [route],
    evidence := { declared := parts, graph := some parts, members := some parts, asil := true,
                  packages := [{ id := 7, revision := 2, authority := some .supported }] },
    capacity := 32, provider := 4, contract := .package 7 2,
    readable := true, check := ⟨4, .package 7 2, true⟩, placed := true }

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

-- Frozen Data-ID vector ID01. Supply the published tuple independently of the constructor.
private def id01 : List UInt8 :=
  [85, 80, 45, 69, 50, 69, 45, 68, 65, 84, 65, 45, 73, 68, 0, 1, 1, 17, 112,
   117, 98, 108, 105, 115, 104, 101, 114, 46, 101, 120, 97, 109, 112, 108, 101,
   18, 52, 0, 1, 1, 128, 1, 128, 1, 0]

-- Local private agreement. Inner toy schema, wrapper, native and a second wrapper are distinct.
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

#guard Wires.E2E.tuple (routeKey channel) (rawSource publisher) =
  some (id01.map UInt8.toBitVec)
#guard worst pkg = 54
#guard servicesReady graph
#guard coversSlots graph 2
#guard !(coversSlots graph 3)
#guard !(imageMode image .report)
#guard install platform pkg pkg setup 1 |>.isSome
#guard (install platform pkg { pkg with slots := 3 } setup 1).isNone
#guard (install platform pkg { pkg with epoch := 43 } setup 1).isNone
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
  qualified actual attempt && (install platform actual actual attempt 1).isNone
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
#guard !(normalized [route, route])
#guard !(uniqueIssues { strict with issues := [deviation, deviation] })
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
#guard (transition .locked { strict with graph := none, members := none }).length = 4
#guard transition .report { strict with graph := some [], members := some [] } = []
#guard buildGate { image with embedded := false, abort := false }
#guard !(releaseGate { image with embedded := false, abort := false } parts)
#guard !(releaseGate { image with wire := { inventory with released := [⟨1, 10⟩] } } parts)
#guard reviewed [⟨1, 9⟩] [⟨1, 10⟩] [(some ⟨1, 9⟩, some ⟨1, 10⟩)]
#guard !(reviewed [⟨1, 9⟩] [] [])
#guard !(reviewed [] [⟨1, 9⟩] [])

private def refused : Setup := { setup with check := { setup.check with passed := false } }

#guard advance (.init 1) (.enter 1 refused) = (.init 2, some .providerFailed)
#guard advance (.init 2) (.enter 1 setup) = (.init 2, some .consumed)
#guard advance (.init 2) (.enter 2 setup) = (.running [route], none)
#guard (advance (.running [route]) (.enter 3 setup)).2 = some .runtime
#guard (advance (.safeStop [route]) .traffic).2 = some .stopped
#guard enterGroup [(.init 1, .enter 1 setup), (.init 1, .enter 1 refused)] =
  [.running [route], .init 2]
#guard restartGroup [.running [route], .safeStop [route]] 5 = [.init 5, .init 5]

/-! ## Shared route settings and the W637 RF2 and RF3 fixtures -/

private def peerEndpoint (q : QoS) : Route :=
  { route with key := 20, requested := q, offered := q }

private def pair (q : QoS) : Setup := { setup with routes := [route, peerEndpoint q] }

#guard (prepare (pair { qos with depth := 4, priority := .cs5, timing := none })).errors = []
#guard modes.all fun m =>
  let cfg := pair { qos with reliable := false, dropOldest := true, history := 1 }
  decide ((prepare { cfg with mode := m }).errors =
    [(.route 12, .conflict .reliability), (.route 12, .conflict .overflow),
     (.route 12, .conflict .history)])
#guard disagreements route { peerEndpoint { qos with reliable := false } with routeId := 13 } = []
#guard (prepare { setup with routes := [route, route] }).errors = [(.setup, .duplicateKey)]
#guard ordinary { route with requested := { qos with depth := 2 } } = some .capability
#guard ordinary { route with requested := { qos with priority := .cs5 } } = some .capability
#guard ordinary { route with requested := { qos with timing := none } } = some .capability

private def helper : UseSite :=
  { part := .part 8 3, kind := .helper, role := 2, permitted := [1],
    accounted := true, runtime := true }

private def both : Evidence := { strict with uses := [helper] }

#guard (transition .report both).map Finding.rule =
  ["req~ssr-strict-declared-graph-finding-unadmitted~1",
   "req~ssr-strict-declared-graph-finding-misused-helper~1",
   "req~ssr-strict-declared-graph-finding-helper-out-of-phase~1"]
#guard (transition .report { both with uses := [{ helper with selected := true }] }).map
  Finding.rule = ["req~ssr-strict-declared-graph-finding-helper-out-of-phase~1"]
#guard (siteTriggers strict { helper with kind := .adapter, declaredRole := some 3 }).length = 3
#guard (siteTriggers strict { helper with kind := .forbiddenCrate }).length = 2
#guard siteTriggers strict { helper with selected := true, runtime := false, role := 1 } = []
#guard (siteTriggers strict { helper with
  kind := .adapter, role := 1, selected := true, accounted := false }).length = 1
#guard (inspectRoute .locked { route with uses := [helper] } setup.evidence).map
  Finding.subject = [.route 12, .route 12, .route 12]
#guard (prepare { setup with evidence := both }).errors.length = 3
#guard (prepare { setup with evidence := both, capacity := 16 }).errors.getLast? =
  some (.setup, .storage)
#guard (prepare { setup with mode := .report, evidence := both }).errors = []
#guard (prepare { setup with mode := .off, evidence := { both with
  issues := [deviation, deviation] } }).errors = []
#guard (prepare { setup with mode := .report, evidence := { both with
  issues := [deviation, deviation] } }).report.map Report.duplicateIssues = some true

private def rf2 : Evidence :=
  { strict with acks := [], unwinding := true, restartMissing := true }

private def rf3 : Evidence :=
  { strict with acks := [], aboveMissing := true, unclassified := true }

#guard [rf2, rf3].all fun e =>
  let cfg := { setup with mode := .report, evidence := e }
  let out := prepare cfg
  out.written && out.errors.isEmpty && (out.report.any fun r =>
    decide (r.findings.map Finding.severity = [.denied, .forbidden, .warning])) &&
    (prepare { cfg with mode := .off }).report.isNone &&
    (prepare { cfg with mode := .off }).errors.isEmpty
#guard (transition .report rf3).map Finding.subject = [.transport, .transport]
#guard (transition .locked { strict with earlyClock := true, sharedQM := true }).map
  Finding.severity = [.warning, .warning]
-- Synthetic dispatcher input only. Production denials name routes.
#guard dispatch .report { subject := .setup, rule := "RF2", severity := .denied, fix := "" } =
  none

private def missingProof : Setup :=
  { setup with routes := [{ route with
    responseBound := none, timingSupport := {},
    assuranceSupport := { record := some (.package 7 2, .missing) } }] }

#guard (prepare { setup with evidence := strict }).stored.any fun r =>
  decide (r.deviations = [(deviation, true, [12])] ∧ r.packages = setup.evidence.packages)
#guard (prepare { setup with mode := .off, evidence := strict }).stored = none
#guard (prepare missingProof).stored.any fun r =>
  decide (r.claims.map (·.support.record) = [none, some (.package 7 2, .missing)]) &&
    r.claims.all (fun c => !c.admitted)
#guard (prepare setup).report.any fun r =>
  decide (r.claims.map (·.support.reset) = [some 3, none])
#guard (prepare { setup with capacity := rows (reportFor setup) }).written
#guard !(prepare { setup with capacity := rows (reportFor setup) - 1 }).written
#guard (prepare { setup with provider := 17 }).errors = [(.transport, .providerFailed)]
#guard (install platform pkg pkg { setup with provider := 17 } 1).isNone
#guard (install platform pkg pkg { setup with contract := .package 7 3 } 1).isNone
#guard (install platform pkg pkg setup 0).isNone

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

private def msgId (n : Fin (2^48)) : Basics.UUID := Basics.V7.pack ⟨n, 0, 7⟩

private def attrs : Basics.UAttributes :=
  { kind := .publish, id := some (msgId 10), source := some publisher,
    encoding := some formats.outer, ttl := 5 }

private def message (block : Block) : Envelope :=
  let raw := serialize block
  { attributes := attrs, metadataBytes := raw.size, payload := some raw }

private def frame (n : Nat) (bytes : List UInt8) : Block :=
  sealBlock (header channel ⟨42, n⟩ bytes.length) bytes

private def good : Envelope := message (frame 0 [1, 7])

private def corrupt : Envelope :=
  message { frame 0 [1, 7] with payload := [1, 8] }

private def takeNow (e : Envelope) (h : History := {}) : Receipt :=
  receive channel h e (some 15) false

private def wrongSource : Envelope :=
  { good with attributes := { attrs with source := some { publisher with authorityName := "" } } }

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
private def sender (n : Nat) : Sender := ⟨channel, 42, n⟩

#guard openPublisher channel 42 = some (sender 0)
#guard openPublisher channel (2^80) = none
#guard (encode (sender 0) [1, 7] false false).block = some (frame 0 [1, 7])
#guard (encode (sender 0) [1, 7] true false).sender = sender 0
#guard (encode (sender 5) [1, 7] false true).sender = sender 6
#guard (encode (sender (2^48 - 1)) [] false false).sender = sender (2^48)
#guard (encode (sender (2^48)) [] false false).error = some .exhausted
#guard sendTrace (sender 0) [⟨[], false, false⟩, ⟨[], true, false⟩, ⟨[], false, true⟩] =
  sender 2
#guard (takeNow good).value = some 7
#guard (takeNow (message (frame 0 []))).value = some 0
#guard (takeNow { good with payload := some #[], metadataBytes := 0 }).error = some .corrupt
#guard (receive channel {} wrongSource none false).error = some .undeclaredSource
#guard (receive channel {} { good with attributes := { attrs with kind := .request } }
  none false).error = some .metadata
#guard (receive channel {} good (some 16) false).error = some .expired
#guard (receive channel {} good none false).error = some .clock
#guard (receive channel {} { good with attributes := { attrs with ttl := 0 } }
  none false).value = some 7
#guard (takeNow { good with attributes := { attrs with encoding := some 3 } }).error =
  some .unprotected
#guard (takeNow corrupt).error = some .corrupt
#guard (takeNow (message (frame 0 [1, 8]))).value = some 8
#guard (takeNow { good with attributes := { attrs with
  source := some { publisher with major := 2 } } }).error = some .mismatch
#guard (receive channel {} good (some 15) true).history.refused .busy = .exact 1
#guard (takeNow good (takeNow good).history).error = some .duplicate

private def malformed : Receipt := takeNow (message (frame 0 [7]))

#guard malformed.error = some .inner
#guard (takeNow good malformed.history).error = some .duplicate
#guard (takeNow (message (frame 1 [1, 9])) malformed.history).value = some 9

/-! ## Canonical delivery, optional Publish routing and assignment boundaries -/

private def withHost (host : String) : Basics.UUri := { publisher with authorityName := host }

private def identityCase (configured observed : String) (id : UInt32) : Bool :=
  let c := { channel with source := withHost configured, dataId := id }
  let packet := message (sealBlock (header c ⟨42, 0⟩ 2) [1, 7])
  let e := { packet with attributes := { attrs with source := some (withHost observed) } }
  channelReady c && expectedId c e == some id &&
    (receive c {} e (some 15) false).value == some 7

-- ID14/15 and ID16/17. The raw spellings remain distinct.
#guard identityCase "[0:0:0:0:0:ffff:c000:201]" "[::ffff:192.0.2.1]" 0x09b5f5ed
#guard identityCase "[0000:0000:0000:0000:0000:ffff:c000:0201]" "[::ffff:192.0.2.1]" 0x09b5f5ed
#guard identityCase "[va.foo:bar]" "[vA.Foo:BAR]" 0xa4ce535b
#guard !(identityCase "publisher.example" "publisher.example" 0)
#guard (takeNow { good with attributes := { attrs with
  sink := some { Basics.UUri.all with authorityName := "site.example" } } }).value = some 7
#guard (takeNow { good with attributes := { attrs with sink := some publisher } }).error =
  some .metadata
#guard ["*", "[::1::]", "bad/host", "bad port", "x:1"].all fun host =>
  let e := { good with attributes := { attrs with source := some (withHost host) } }
  decide (preflight channel e = some .metadata)
#guard !(metadataOK { good with attributes := { attrs with id := none } })
#guard !(metadataOK { good with attributes := { attrs with id := some ⟨0, 0⟩ } })
#guard !(metadataOK { good with payload := none, metadataBytes := 0 })
#guard !(metadataOK { good with attributes := { attrs with encoding := none } })

private def localPublisher : Channel :=
  { channel with
    source := withHost "", locality := .named "publisher.example",
    peer := .named "publisher.example" }

#guard channelReady localPublisher
#guard (receive localPublisher {} wrongSource (some 15) false).value = some 7
#guard !(channelReady { localPublisher with peer := .missing })
#guard !(channelReady { localPublisher with locality := .missing })
#guard !(channelReady { localPublisher with locality := .named "" })
#guard !(channelReady { localPublisher with locality := .explicitNone })
#guard !(channelReady { localPublisher with locality := .named "other" })
#guard Wires.E2E.context .explicitNone = some ""
#guard Wires.E2E.context .missing = none

private def formatReady (f : Formats) : Bool :=
  channelReady { channel with formats := f }

#guard carriedId 65536 = none
#guard carriedId (2^32) = none
#guard carriedId 0xffff = some 0xffff
#guard !formatReady { formats with agreed := false }
#guard [0, 1, 0xe123, 0xffff, 0xf002, 0xf003, 0xf004].all fun id =>
  !formatReady { formats with outer := id }
#guard formatReady { formats with outer := 0xfffe }
#guard metadataOK { good with attributes := { attrs with encoding := some 0xffff } }
#guard !(channelReady { channel with limit := 0 })
#guard !(channelReady { channel with limit := 256 })
#guard channelReady { channel with limit := 255 }

/-! ## Replay diagnostics and resynchronization -/

private def atFour : History := (takeNow (message (frame 4 []))).history
private def skipped : History := (takeNow (message (frame 6 [])) atFour).history
private def late : Receipt := takeNow (message (frame 5 [])) skipped

#guard pending skipped = 1
#guard skipped.joinedAt = some ⟨42, 4⟩
#guard skipped.neverArrived = .exact 4
private def contended := (receive channel {} good (some 15) true).history
#guard (takeNow good contended).history.neverArrived = .exact 0
#guard (takeNow (message (frame 4 [])) contended).history.neverArrived = .unknown
#guard skipped.gaps = .exact 1
#guard skipped.lost = .exact 0
#guard skipped.ref.map (·.window.holes) = some [5]
#guard late.error = some .late
#guard late.history.late = .exact 1
#guard (takeNow (message (frame 5 [])) late.history).error = some .duplicate
#guard (takeNow (message (frame 69 [])) skipped).history.lost = .exact 1
#guard (takeNow (message (frame 69 [])) late.history).history.lost = .exact 0
#guard (judgeWindow ⟨5, 100, []⟩ 4).refusal = some .belowFloor
#guard (judgeWindow ⟨5, 100, []⟩ 5).refusal = some .outside
#guard saturating (2^32 - 1) 1 = 2^32 - 1
#guard recovery [0, 1, 2] = [some .stale, some .stale, none]
#guard recovery [1, 0, 2] = [some .stale, some .stale, some .stale]
#guard recovery [0, 2, 1, 3] = [some .stale, some .stale, some .stale, none]
#guard (replay true 2 skipped.ref ⟨43, 0⟩).change = .restart
#guard (replay true 2 skipped.ref ⟨43, 0⟩).lost = 1

private def recordStamp (h : History) (s : Stamp) : History :=
  remember h s (replay true 2 h.ref s)

private def restart := recordStamp atFour ⟨43, 1⟩
private def saturated := recordStamp {} ⟨42, 2^32⟩

#guard restart.adoption = some ⟨⟨43, 1⟩, .exact 1, .exact 1⟩
#guard restart.neverArrived = .exact 5
#guard (recordStamp {} ⟨42, 2^32 - 1⟩).neverArrived = .exact (2^32 - 1)
#guard saturated.neverArrived = .saturated
#guard saturated.complete
#guard (recordStamp (recordStamp contended ⟨42, 4⟩) ⟨43, 0⟩).neverArrived = .unknown
#guard (recordStamp (recordStamp contended ⟨42, 4⟩) ⟨43, 0⟩).adoption =
  some ⟨⟨43, 0⟩, .exact 0, .exact 0⟩
#guard (recordStamp { atFour with observed := [⟨43, 0⟩, ⟨43, 2⟩] } ⟨43, 3⟩).adoption =
  some ⟨⟨43, 3⟩, .exact 3, .exact 1⟩

-- W637 SS11 uses every intermediate delivery. Five was consumed and has no late copy.
private def failedFive := encode (sender 5) [1, 5] false true
private def emittedSix := encode failedFive.sender [1, 6] false false

#guard failedFive.error = some .encode
#guard emittedSix.block = some (frame 6 [1, 6])
#guard (encode emittedSix.sender [] false false).block = some (frame 7 [])
#guard (encode (encode (sender (2^48 - 1)) [] false true).sender [] false false).error =
  some .exhausted

private def through68 :=
  (List.range' 7 62).foldl (fun h n => recordStamp h ⟨42, n⟩) skipped

#guard pending through68 = 1
#guard through68.lost = .exact 0
#guard (recordStamp through68 ⟨42, 69⟩).lost = .exact 1
#guard pending (recordStamp through68 ⟨42, 69⟩) = 0

-- FG7 injects arithmetic states only into accumulating counters, never the pending gauge.
private def injected (f : Figure) : History :=
  { lost := f, gaps := f, late := f, restarts := f, resyncs := f, refused := fun _ => f }

private def figuresAdvance (before after : Figure) : Bool :=
  let h := injected before
  let advance := fun d => remember h ⟨1, 0⟩ d
  let losses := advance { next := none, gap := true, lost := 1 }
  let lateCopy := advance { next := none, refusal := some .late }
  let restarted := advance { next := none, change := .restart }
  let adopted := advance { next := none, change := .resync }
  let kinds : List Fault := [.busy, .belowFloor, .outside, .duplicate, .late, .stale]
  decide (losses.gaps = after ∧ losses.lost = after ∧ lateCopy.late = after ∧
    restarted.restarts = after ∧ adopted.resyncs = after) &&
    kinds.all fun k => decide ((refuse h k).refused k = after)

#guard figuresAdvance (.exact (2^32 - 2)) (.exact (2^32 - 1))
#guard figuresAdvance (.exact (2^32 - 1)) .saturated
#guard figuresAdvance .saturated .saturated
#guard (recordStamp through68 ⟨42, 69⟩).complete = false
#guard (recordStamp (recordStamp through68 ⟨42, 69⟩) ⟨43, 1⟩).neverArrived = .unknown

-- W637 FG7 request control. The corresponding Publish late frame fills without delivery.
private def requestFull := Wires.Replay.judge .request (Wires.Replay.start 4) 68
private def requestFill := Wires.Replay.judge .request requestFull.window 30

#guard requestFull.gap
#guard requestFull.window.seenBitmap.toList.count false = 63
#guard requestFill.window.seenBitmap.toList.count false = 62
#guard requestFill.refusal = none
#guard pending (recordStamp atFour ⟨42, 68⟩) = 63
#guard pending (recordStamp (recordStamp atFour ⟨42, 68⟩) ⟨42, 30⟩) = 62

/-! ## Installed mixed traffic and autonomous cleanup -/

private def offer (who : Nat) (e : Envelope) : Input :=
  .offer who e (some 15) ⟨10, 12⟩

private def traffic : List Input :=
  [offer 4 good, offer 8 corrupt, .take 0 (some 15) false,
   offer 8 good, offer 8 corrupt, .take 0 (some 15) false]

private def initial : Receiver pkg := { instanceId := 1 }

private def active : Receiver pkg := run pkg initial traffic
private def held : Cell := active.cells 0
private def ticket : Token := token (poolId pkg 1) 0 held
private def returning : Receiver pkg := run pkg active [.submit ticket, .service 0]
private def done : Receiver pkg := run pkg returning [.complete ticket .returned]

#guard (install platform pkg pkg setup 1).any fun r =>
  decide (((run pkg r traffic).cells 0).bytes = [7])
#guard active.losses (.other .excluded) = 1
#guard active.losses .e2e = 1
#guard active.losses .newest = 1
#guard held.stage = .held
#guard (step pkg active (.take 0 none false)).refusal = some .pressure
#guard (step pkg active (offer 8 wrongSource)).cost = 44
#guard (step pkg active (offer 8 (message (frame 1 (List.replicate 9 0))))).cost = 10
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

#guard (updatePool (poolId pkg 1) 2 twin 1 (.confirm ticket .returned)).2 = .rejected
#guard (updatePool (poolId pkg 1) 2 twin 0 (.confirm ticket .returned)).2 = .restored
#guard (step pkg returning (.complete { ticket with generation := 0 } .returned)).status =
  some .rejected

-- Independently exercise binding-owned credit and a blocked dispatch in the same pool.
private def bindingTrace : List (Nat × Command) :=
  let t : Token := { pool := poolId pkg 1, index := 1, owner := .binding, generation := 1 }
  [(1, .acquire .binding [9]), (1, .submit t), (1, .dispatch),
   (1, .confirm t .blocked), (1, .confirm t .returned), (1, .confirm t .returned)]

private def released : Cell := runPool (poolId pkg 1) 2 (fun _ => {}) bindingTrace 1

#guard released.stage = .free
#guard released.physical = 1
#guard released.bindingCredits = 1
#guard released.elementCredits = 1
#guard released.issued = 1

/-! ## Push admission, pull acquisition, loss accounting and restart -/

private def pushTiming := { timing with binding := .push, latency := 0 }

private def pushPkg : Package :=
  let settings := { qos with timing := some pushTiming }
  { pkg with
    timing := pushTiming, route := { route with requested := settings, offered := settings } }

private def pushSetup : Setup := { setup with routes := [pushPkg.route] }

private def newer : Envelope :=
  { message (frame 1 [1, 8]) with attributes := { attrs with id := some (msgId 16) } }

private def missing : Envelope :=
  { attributes := { attrs with encoding := none }, metadataBytes := 0, payload := none }

private def otherFormat := { good with attributes := { attrs with encoding := some 0xf002 } }

private def push (e : Envelope) (wall : Option Nat) : Input := .offer 8 e wall ⟨16, 16⟩
private def base : Receiver pushPkg := { instanceId := 1 }
private def stale := step pushPkg base (push good (some 16))
private def queued := run pushPkg base [push good (some 15)]

#guard stale.refusal = some .expired
#guard stale.next.binding.sample = none
#guard stale.next.monitor.serial = 0
#guard (step pushPkg queued (push good (some 16))).next.binding.sample = some good
#guard (step pushPkg queued (.take 0 (some 16) false)).refusal = some .expired
#guard (install platform pushPkg pushPkg pushSetup 1).any fun r =>
  let state := run pushPkg r [push good (some 16), push newer (some 16)]
  let out := step pushPkg state (.take 0 (some 16) false)
  out.delivered == some 8 && out.next.losses (.other .expired) == 1 &&
    out.next.losses .newest == 0 && out.next.monitor.serial == 1
#guard (step pushPkg base (push wrongSource none)).refusal = some .undeclaredSource
#guard (step pushPkg base (push missing none)).refusal = some .clock
#guard (step pushPkg base (push otherFormat (some 16))).refusal = some .expired
#guard (step pushPkg queued (push missing none)).next.monitor = queued.monitor
#guard [missing, otherFormat].all fun e =>
  let out := step pushPkg base (push e (some 15))
  decide (out.refusal = some .unprotected ∧ out.loss = some .unprotected) &&
    out.next.losses .unprotected == 1 && out.next.losses .e2e == 0
#guard (run pushPkg base [push { good with payload := some #[], metadataBytes := 0 } (some 15),
  .take 0 (some 15) false]).losses .e2e = 1
#guard (step pushPkg queued (push newer (some 16))).loss = some .newest
#guard (step pushPkg queued (push newer (some 16))).next.monitor.serial = 2
#guard (step pushPkg queued (push newer (some 16))).next.binding.sample = some good

private def evictPkg : Package :=
  let settings := { pushPkg.route.requested with dropOldest := true }
  { pushPkg with route := { pushPkg.route with requested := settings, offered := settings } }

private def evicted := run evictPkg { instanceId := 1 }
  [push good (some 15), push newer (some 16)]

#guard evicted.losses .oldest = 1
#guard evicted.losses .newest = 0
#guard evicted.binding.sample = some newer
#guard evicted.binding.acquired = 2
#guard evicted.binding.released = 1
#guard (step pkg active (.take 0 none false)).loss = none
#guard (step pkg active (.take 0 none false)).next.blockedPolls = 1

private def pullStale := step pkg initial (.offer 8 good (some 16) ⟨10, 20⟩)
#guard pullStale.next.monitor.origin = 20
#guard pullStale.next.binding.sample = some good
#guard (step pkg pullStale.next (.take 0 (some 16) false)).refusal = some .expired
#guard (step pkg initial (.offer 8 good none ⟨0, 25⟩)).refusal = some .arrivalReport
#guard (step pkg initial (.offer 8 good none ⟨20, 10⟩)).next.monitor.serial = 0
#guard active.monitor.serial = 3
#guard active.binding.acquired = 3
#guard active.binding.released = 3
#guard (run pkg active (scheduledInputs [⟨1061, 3, true⟩] 3
  ⟨1063, 1072, 1092, 1122⟩)).monitor.reacted = some 1122
#guard (reinstall platform pkg pkg setup active).isNone
#guard (reinstall platform pkg pkg setup pullStale.next).isNone
#guard (reinstall platform pkg pkg setup done).any fun fresh =>
  let second := run pkg fresh [offer 8 newer, .take 0 (some 16) false]
  let old := step pkg second (.submit ticket)
  fresh.instanceId == 2 && decide (old.status = some .rejected) &&
    decide ((old.next.cells 0).stage = .held ∧ (old.next.cells 0).bytes = [8])

end Examples

end UPProtocol.Safety

/-! ## Audit dependencies by defining module, including generated and private declarations -/

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let mut inspected := 0
  let mut theorems := 0
  let mut other := 0
  let mut seen := []
  for (name, info) in env.constants.toList do
    let idx := env.getModuleIdxFor? name
    let owner := (idx.map fun i => env.header.moduleNames[i.toNat]!).getD env.mainModule
    if [`UPProtocol.Spec.Safety, `UPProtocol.Thm.Safety, `UPProtocol.Examples.Safety].any
        (fun root => root.isPrefixOf owner) then
      inspected := inspected + 1
      unless seen.contains owner do seen := owner :: seen
      if let .thmInfo _ := info then
        theorems := theorems + 1
        if name.getRoot != `UPProtocol then other := other + 1
      for ax in ← Lean.collectAxioms name do
        unless [`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "Disallowed dependency {ax} in {owner}, declaration {name}"
  if theorems == 0 || !seen.contains `UPProtocol.Spec.Safety.Replay ||
      !seen.contains `UPProtocol.Thm.Safety.Trace then
    throwError "Missing Safety verification coverage"
  IO.println s!"Safety checked {inspected} declarations, {theorems} theorems ({other} other roots)"
