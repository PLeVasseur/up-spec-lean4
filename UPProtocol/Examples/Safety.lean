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
  `req~ssr-element-configurations~3`
* safety/requirements/up-rust/up-l1/peers/faulty-peer-model.adoc `req~ssr-peer-fault-model~1`
* safety/requirements/up-rust/up-l1/runtime/bounded-work-and-waits.adoc
  `req~ssr-bound-work-peer-independent~1`, `req~ssr-no-drain-until-silent~1`
* safety/elements/up-rust/assumptions-of-use/timing-budgets-and-fit.adoc
  `aou~seooc-deployment-within-timing-package~1`
* up-l1/wires/e2e/replay-window.adoc `req~wire-e2e-window-judges-frame~1`
  `req~wire-e2e-window-late-bit-set~1`, `req~wire-e2e-reference-change-lost~1`
* up-l1/wires/e2e/incarnations-and-resync.adoc `req~wire-e2e-run-extended~1`
  `req~wire-e2e-other-restart-cost~2`, `req~wire-e2e-receiver-at-most-one-retired~1`
* safety/requirements/up-rust/up-l1/wires/e2e/diagnostic-figures.adoc
  `req~ssr-e2e-figures-saturating~1`, `req~ssr-e2e-gap-counted-at-once~1`
* safety/elements/up-rust/strict-mode/how-checks-run.adoc
  `req~ssr-strict-report-capacity-preflight~2`, `req~ssr-strict-report-capacity-shortage-refused~1`
* safety/requirements/up-rust/up-l1/runtime/synchronous-traffic-and-qos-declarations.adoc
  `req~ssr-qos-neither-asil-refused~2`, `req~ssr-qos-neither-asil-reported~2`
* safety/requirements/up-rust/up-l1/runtime/qos-timing-and-overflow.adoc
  `req~ssr-claim-admitted-on-evidence~1`, `req~ssr-detection-bound-refused~2`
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
                  level := some .b,
                  certificates := [⟨12, .timing (.response 182), route.timingSupport, [6]⟩,
                    ⟨12, .timing (.detection 1084), route.timingSupport, [6]⟩,
                    ⟨12, .assurance .asilB, route.assuranceSupport, [6]⟩],
                  packages := [{ id := 7, revision := 2, authority := some .supported }],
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
#guard worst pkg = 182
#guard servicesReady graph
#guard coversSlots graph 2
#guard !(coversSlots graph 3)
#guard !(imageMode image .report)
#guard install platform pkg pkg setup 1 |>.isSome
#guard (install platform pkg { pkg with slots := 3 } setup 1).isNone
#guard (install platform pkg { pkg with epoch := 43 } setup 1).isNone
#guard !(qualified { pkg with costs := ⟨0, 0, 0, 0, 0⟩ } setup)
-- S04 actual-context checks: the package's execution context must be one of the route's
-- declared contexts, and the releaser-bound compatibility record must cover it.
#guard qualified pkg setup
#guard !(qualified { pkg with context := 7 } setup)
private def otherCtxEvidence : Evidence :=
  { setup.evidence with compatRecords := [{ package := .package 7 2, releaser := .supported,
                                            components := [.part 8 3], contexts := [99] }] }
#guard !(qualified { pkg with records := otherCtxEvidence }
  { setup with evidence := otherCtxEvidence })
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
#guard (budgetFindings .report [{ route with budget := some 1 }]).length = 1
#guard (prepare { setup with mode := .enforce, routes := [{ route with budget := some 1 }] }).errors
  |>.any fun e => e.1 == .route 12
#guard (buildRoute .off { route with assessed := none } setup.evidence).error.isSome
#guard ordinary { route with
  finite := none, responseBound := none, assurance := none, assessed := none } setup.evidence = none

private def deviation : Issue :=
  { source := .part 8 3, id := 42, revision := 2, qualifier := some 5, failure := false,
    superseded := [1] }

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
#guard (ackRows [route] strict).map (·.status) = [.stale, .current]
#guard (ackRows [route] strict).map (·.valid) = [true, true]
-- S06: only a revision in the deviation's known superseded history is `stale`; an unknown lower
-- revision is `unmatched`. Active revision 4 with known history `[3]`: 3 is stale, 1 unmatched.
private def dev4 : Issue := { deviation with revision := 4, superseded := [3] }
private def dev4Acks : Evidence :=
  { strict with issues := [dev4], acks := [{ ack with revision := 3 }, { ack with revision := 1 }] }
#guard (ackRows [route] dev4Acks).map (·.status) = [.stale, .unmatched]
#guard (ackRows [route] { strict with acks := [{ ack with revision := 0 }] }).map (·.status) =
  [.unmatched]
#guard reached route { deviation with failure := true }
#guard !(reached { route with fact := some 6 } { deviation with failure := true })
#guard (finding 19 [ack] { deviation with failure := true }).severity = .forbidden
#guard (selectMode true (some .enforce)).isNone
#guard (selectMode true none).isSome
#guard (advance (.init 1) (.enter 1 { setup with utcNs := none })).2 =
  some ⟨.transport, .clocks setup.provider .nonSetter, some setup.provider,
    .nonSetter .clockUnreadable, []⟩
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

#guard advance (.init 1) (.enter 1 refused) =
  (.init 2, some ⟨.transport, .providerFailed refused.provider .providerSetter,
    some refused.provider, .setter .clockProvider, []⟩)
#guard advance (.init 2) (.enter 1 setup) =
  (.init 2, some ⟨.setup, .consumed, none, .nonSetter .handleConsumed, []⟩)
#guard advance (.init 2) (.enter 2 setup) = (.running [route], none)
#guard (advance (.running [route]) (.enter 3 setup)).2 =
  some ⟨.transport, .runtime, none, .nonSetter .invalidPhase, []⟩
#guard (advance (.safeStop [route]) .traffic).2 =
  some ⟨.transport, .stopped, none, .nonSetter .instanceStopped, []⟩
#guard (enterGroup ⟨.locked, [⟨1, 1, 1, setup⟩, ⟨2, 1, 1, refused⟩], [],
    4096, setup.repository, setup.statuses⟩).outcomes.map
  GroupOutcome.phase =
  [.running [route], .init 2]
private def endedGroup : List Phase := [.running [route], .safeStop [route]]

private def endedGroupEvidence : SupervisorDomainEnd endedGroup :=
  { domain := ⟨1, 0, endedGroup, [⟨1, true⟩, ⟨2, true⟩], [1, 4]⟩,
    coversWholeDomain := rfl,
    participantsUnique := by decide,
    coversParticipants := by decide,
    domainEnded := rfl,
    historyCoversLive := by intro n hn; simp [endedGroup] at hn,
    historyPerMember := by decide,
    nextIncarnation := 1,
    freshIncarnation := by decide,
    freshToken := 5,
    tokenFresh := by intro n hn; simp at hn; omega }

#guard restartGroup endedGroup endedGroupEvidence = [.init 5, .init 5]

-- The caller lists every live setup once. ID 4 represents an omitted setup in disjoint memory.
-- Setup 2 fails its provider check before setup 3 can run.
private def partialCall : GroupCall :=
  ⟨.locked, [⟨1, 1, 1, setup⟩, ⟨2, 1, 1, refused⟩, ⟨3, 1, 1, setup⟩], [4],
    0, setup.repository, setup.statuses⟩

#guard
  let c := requiredGroupCapacity partialCall
  let out := enterGroup { partialCall with capacity := c }
  c == requiredGroupCapacity { partialCall with omitted := [] } + 2 &&
    enterGroup { partialCall with capacity := c - 1 } == ⟨[], false, some .storage, none⟩ &&
    out.preflight.isNone && !out.success &&
    out.outcomes.map GroupOutcome.attempted == [true, true, false] &&
    out.outcomes.map GroupOutcome.phase == [.running [route], .init 2, .init 1] &&
    out.outcomes.map GroupOutcome.errors ==
      [[], [(.transport, .providerFailed refused.provider .providerSetter)], []] &&
    out.report.any fun r =>
      groupRows r ≤ c && r.finalCheck == .failed && r.members == out.outcomes &&
        r.findings == [2, 3, 4].map (fun id => (id, survivorFinding)) &&
        r.refusals == [2, 3, 4].map (fun id => (id, .policy survivorFinding))

-- An omitted-only call needs a final report even without member checks in active modes.
#guard modes.all fun m =>
  let g := { partialCall with mode := m, members := [] }
  let c := requiredGroupCapacity g
  let out := enterGroup { g with capacity := if m == .off then 0 else c }
  out.preflight.isNone && out.outcomes.isEmpty &&
    if m == .off then out.success && out.report.isNone
    else out.success == (m == .report) && out.report.any fun r =>
      r.finalCheck == .failed && r.findings == [(4, survivorFinding)] &&
        r.refusals == (if m == .report then [] else [(4, .policy survivorFinding)]) &&
        r.duties.length == 14 && r.items.length == 15 && groupRows r ≤ c

#guard
  let member : GroupMember := ⟨1, 1, 1, { setup with capacity := requiredCapacity setup - 1 }⟩
  let g := { partialCall with members := [member] }
  enterGroup { g with capacity := requiredGroupCapacity g } == ⟨[], false, some .storage, none⟩

/-! ## Shared route settings and the RF2 and RF3 fixtures -/

private def peerEndpoint (q : QoS) : Route :=
  { route with key := 20, requested := q, offered := q }

private def pair (q : QoS) : Setup := { setup with routes := [route, peerEndpoint q] }

#guard (prepare (pair
  { qos with depth := 4, priority := .cs5, timing := none, eventOnly := true })).errors = []
#guard modes.all fun m =>
  let cfg := pair { qos with reliable := false, dropOldest := true, history := 1 }
  decide ((prepare { cfg with mode := m }).errors =
    [(.route 12, .conflict .reliability), (.route 12, .conflict .overflow),
     (.route 12, .conflict .history)])
#guard disagreements route { peerEndpoint { qos with reliable := false } with routeId := 13 } = []
#guard (prepare { setup with routes := [route, route] }).errors = [(.setup, .duplicateKey)]
#guard ordinary { route with requested := { qos with depth := 2 } }
  setup.evidence = some (.qosMismatch [.depth])
#guard ordinary { route with requested := { qos with priority := .cs5 } }
  setup.evidence = some (.qosMismatch [.priority])
#guard ordinary { route with requested := { qos with timing := none } }
  setup.evidence = some (.qosMismatch [.timing])

private def helper : UseSite :=
  { part := .part 8 3, kind := .helper, role := 2, permitted := [1],
    accounted := true, runtime := true }

private def both : Evidence := { strict with uses := [helper] }

#guard (transition .report both).map Finding.rule =
  ["req~ssr-strict-declared-graph-finding-unadmitted~1",
   "req~ssr-strict-declared-graph-finding-misused-helper~1",
   "req~ssr-strict-declared-graph-finding-helper-out-of-phase~1",
   "req~ssr-strict-rule-helper-declaration~1"]
#guard (transition .report { both with uses := [{ helper with selected := true }] }).map
  Finding.rule = ["req~ssr-strict-declared-graph-finding-helper-out-of-phase~1",
    "req~ssr-strict-rule-helper-declaration~1"]
#guard (siteTriggers strict { helper with kind := .adapter, declaredRole := some 3 }).length = 4
#guard (siteTriggers strict { helper with kind := .forbiddenCrate }).length = 2
#guard siteTriggers strict
  { helper with selected := true, runtime := false, role := 1, declaredRole := some 1 } = []
#guard (siteTriggers strict { helper with selected := true, runtime := false, role := 1 }).map
  Trigger.rule = ["req~ssr-strict-rule-helper-declaration~1"]
private def plainAdapter : UseSite :=
  { helper with kind := .adapter, selected := true, runtime := false, role := 1 }
#guard (siteTriggers strict plainAdapter).map Trigger.rule =
  ["req~ssr-strict-rule-adapter-declaration~1"]
private def unaccounted : UseSite :=
  { helper with
    kind := .adapter
    role := 1
    selected := true
    accounted := false
    declaredRole := some 1 }
#guard (siteTriggers strict unaccounted).length = 1
#guard (inspectRoute .locked { route with uses := [helper] } setup.evidence).map
  Finding.subject = [.route 12, .route 12, .route 12, .route 12]
#guard (prepare { setup with evidence := both }).errors.length = 4
-- Declared and observed roles are crossed for helpers and adapters.
private def goodHelper : UseSite :=
  { helper with selected := true, runtime := false, role := 1, declaredRole := some 1 }
#guard (siteTriggers strict { goodHelper with declaredRole := some 2 }).map Trigger.rule =
  ["req~ssr-strict-declared-graph-finding-helper-out-of-phase~1"]
#guard (siteTriggers strict { goodHelper with role := 2 }).map Trigger.rule =
  ["req~ssr-strict-declared-graph-finding-helper-out-of-phase~1"]
#guard (siteTriggers strict { goodHelper with kind := .adapter, declaredRole := some 3 }).map
  Trigger.rule = ["req~ssr-strict-declared-graph-finding-adapter-declared-out-of-role~1",
    "req~ssr-strict-declared-graph-finding-adapter-used-out-of-role~1",
    "req~ssr-strict-rule-adapter-role~2"]
#guard (siteTriggers strict { goodHelper with kind := .adapter, role := 2 }).map
  Trigger.rule = ["req~ssr-strict-declared-graph-finding-adapter-used-out-of-role~1",
    "req~ssr-strict-rule-adapter-role~2"]
#guard siteTriggers strict { goodHelper with kind := .adapter } = []
private def withAdapter : Setup :=
  let kinds := [ResourceGuarantee.cleanup, .recover]
  let deps := kinds.map fun g => (Source.package 7 2, 8, g)
  { setup with
    routes := [{ route with uses := [{ goodHelper with kind := .adapter, runtime := true }] }]
    helperScopes := [8], helperContexts := [(8, [6])], helperParts := [(8, parts)]
    helperPackages := [(8, .package 7 2)]
    contractDependencies := deps, packageDependencies := deps
    guarantees := kinds.map fun g =>
      { scope := .helper 8, guarantee := g, kind := some .helperLocal, required := false,
        state := .established, configuration := some (.package 7 2), evidence := some (.part 8 3),
        message := some 77, covered := some [1], closure := some [1], contexts := some [6],
        phases := some [1], domain := some .notApplicable, causes := some .notApplicable }
    reachability := kinds.map fun g => ⟨.helper 8, g, 77, [1], [1]⟩
    operations := kinds.map fun g =>
      ⟨.package 7 2, .supported, .part 8 3, .helper 8, g, 77, 1⟩ }
#guard (prepare withAdapter).errors.isEmpty
#guard [ResourceGuarantee.cleanup, .recover].all fun kind =>
  let kept := withAdapter.guarantees.filter (·.guarantee != kind)
  let s := { withAdapter with guarantees := kept }
  guaranteeErrors s == [(.setup, .guarantee (.helper 8) kind .omitted)] &&
    modes.all fun m => (prepare { s with mode := m }).errors.contains
      (.setup, .guarantee (.helper 8) kind .omitted)
#guard (prepare { withAdapter with routes := [{ route with uses := [{ goodHelper with
  kind := .adapter, runtime := true, declaredRole := none }] }] }).errors.length = 1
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
#guard (transition .locked { strict with sharedQM := true } (some 0) 1).map
  Finding.severity = [.warning, .warning]
-- Synthetic dispatcher input only. Production denials name routes.
#guard dispatch .report { subject := .setup, rule := "RF2", severity := .denied, fix := "" } =
  none

private def missingProof : Setup :=
  { setup with routes := [{ route with
    responseBound := none, timingSupport := {},
    assuranceSupport := { record := .given (.package 7 2, .missing) } }] }

#guard (prepare { setup with evidence := strict }).stored.any fun r =>
  decide (r.deviations = [(deviation, true, [12])] ∧ r.packages = setup.evidence.packages)
#guard (prepare { setup with mode := .off, evidence := strict }).stored = none
#guard (prepare missingProof).stored.any fun r =>
  decide (r.claims.map (·.support.record) =
    [.absent .undeclared, .given (.package 7 2, .missing)]) &&
    r.claims.all (fun c => !c.admitted)
#guard (prepare setup).report.any fun r =>
  decide (r.claims.map (·.support.reset) = [.given (.scope 3), .absent .undeclared])
-- Each missing condition blocks the corresponding claim in every mode.
private def failedTiming : Route :=
  { route with timingSupport := { route.timingSupport with
    record := .given (.part 8 3, .failed) } }
private def missingAssurance : Route :=
  { route with assuranceSupport.record := .given (.package 7 2, .missing) }
#guard ordinary failedTiming setup.evidence = some (.unestablished .timing (.state .failed))
#guard ordinary missingAssurance setup.evidence = some (.unestablished .assurance (.state .missing))
#guard [Mode.off, .report, .enforce, .locked].all fun m =>
  (buildRoute m failedTiming setup.evidence).error == some (.unestablished .timing (.state .failed))
    && (buildRoute m missingAssurance setup.evidence).error ==
      some (.unestablished .assurance (.state .missing))
-- Both support checks pass. A zero-depth request still fails on its own terms.
private def zeroDepth : Route :=
  { route with requested.depth := 0, offered.depth := 0 }
#guard (zeroDepth.timingSupport.missing zeroDepth .timing setup.evidence).isNone &&
  (zeroDepth.assuranceSupport.missing zeroDepth .assurance setup.evidence).isNone &&
  modes.all fun m => (buildRoute m zeroDepth setup.evidence).error == some .depth
#guard ordinary { route with assuranceSupport.record := .given (.package 9 9, .established) }
  setup.evidence = some (.unestablished .assurance (.stale (.package 9 9)))
private def phaseless : ClaimSupport := { route.timingSupport with phases := .absent .missing }
#guard ordinary { route with timingSupport := phaseless } setup.evidence =
  some (.unestablished .timing .phases)
-- Undeclared, missing and unavailable stay distinct in the report, and
-- the declared `not applicable` domain is a value, not an absence.
private def absences : ClaimSupport :=
  { route.timingSupport with phases := .absent .missing, faults := .absent .unavailable,
                             reset := .given .notApplicable }
#guard (prepare { setup with routes := [{ route with timingSupport := absences }] }).report.any
  fun r => r.claims.any fun c => c.support.phases = .absent .missing &&
    c.support.faults = .absent .unavailable && c.support.reset = .given .notApplicable
#guard (prepare { setup with routes := [failedTiming] }).stored.any fun r =>
  r.claims.all (fun c => !c.admitted)
-- Functional-only control: no claims, no support needed.
private def functional : Route :=
  { route with
    finite := none
    assurance := none
    assessed := none
    timingSupport := {}
    assuranceSupport := {} }
#guard ordinary functional setup.evidence = none
-- With no mandatory claim, removing the package offer isolates strict policy.
#guard modes.all fun m =>
  let out := buildRoute m functional { setup.evidence with packages := [] }
  let ok := buildRoute m functional setup.evidence
  let f : Finding :=
    { subject := .route 12, rule := "req~ssr-strict-rule-package-unoffered~1",
      severity := .forbidden, fix := "Supply this package revision",
      input := .package (some 19) (.route 12) (some (7, 2)) }
  ok.error.isNone && ok.findings.isEmpty &&
    out.findings == (if m == .off then [] else [f]) &&
    out.error == (if m == .enforce || m == .locked then some (.policy f) else none)

-- The exact package revision needs a disclosure, an authority and compatibility.
#guard (buildRoute .locked route { setup.evidence with packages := [] }).error.isSome
#guard (buildRoute .locked route { setup.evidence with
  packages := [{ id := 7, revision := 2, authority := none }] }).error.isSome
#guard (buildRoute .locked route { setup.evidence with
  packages := [{ id := 7, revision := 2, authority := some .gap }] }).error.isSome
#guard (buildRoute .locked route { setup.evidence with
  packages := [{ id := 7, revision := 1, authority := some .supported }] }).error.isSome
#guard (buildRoute .locked route { setup.evidence with compatibility := [] }).error.isSome
#guard (buildRoute .report route { setup.evidence with packages := [] }).error.isSome
#guard (buildRoute .report route { setup.evidence with packages := [] }).findings.map
  Finding.rule = ["req~ssr-strict-rule-package-unoffered~1"]
private def extended : PackageRow := { id := 7, revision := 2, authority := some (.extension "c") }
private def extendedCompat : CompatRecord :=
  { package := .package 7 2, releaser := .extension "c", components := [.part 8 3],
    contexts := [6] }
#guard (buildRoute .locked route
  { setup.evidence with packages := [extended], compatRecords := [extendedCompat] }).error.isNone
-- A used part missing from the sources is reached and reported as inconsistent.
private def knownFailure : Issue := ⟨.part 9 1, 1, 1, none, true, []⟩
private def hidden : Route :=
  { route with uses := [{ goodHelper with part := .part 9 1 }] }
#guard reached hidden knownFailure
#guard (buildRoute .locked hidden { setup.evidence with issues := [knownFailure] }).error.isSome
#guard ((buildRoute .report hidden setup.evidence).findings.map Finding.rule).contains
  "req~ssr-strict-known-failure-scope-no-unproved-exclusion~1"
#guard !reached route knownFailure
-- Scope, guarantee, package class, coexistence and item rows are all present.
#guard (reportFor setup).scopes = [⟨12, some .asilB, some .asilB, false⟩]
#guard (reportFor { setup with routes := [functional] }).scopes = [⟨12, none, none, true⟩]
#guard (reportFor setup).guarantees.map GuaranteeRow.declared = [none, none, none, none]
private def acquireDecl : GuaranteeDecl :=
  { scope := .route 12, guarantee := .acquire, kind := some .routeScoped,
    required := true, message := some 77,
    state := .established, configuration := some (.package 7 2), evidence := some (.part 8 3),
    covered := some [1], closure := some [1], contexts := some [6], phases := some [1],
    domain := some .notApplicable, causes := some .notApplicable }
#guard (reportFor { setup with guarantees := [acquireDecl] }).guarantees.map
  GuaranteeRow.admitted = [false, true, false, false]
#guard coverageGap setup acquireDecl = none
#guard coverageGap { setup with operations := [] } acquireDecl = some (.operation 1)
#guard coverageGap setup { acquireDecl with message := some 78 } = some (.message 77 (some 78))
#guard coverageGap { setup with operations := setup.operations.map fun op =>
  { op with releaser := .extension "c" } } acquireDecl = some (.operation 1)
#guard modes.all fun m =>
  let s := { setup with
    mode := m, guarantees := [acquireDecl], evidence.members := some [.package 7 2] }
  (prepare s).errors.contains (.route 12, .guarantee (.route 12) .acquire (.component (.part 8 3)))
#guard
  let row := guaranteeRow { setup with guarantees := [{ acquireDecl with kind := none }] }
    (.route 12) .acquire
  row.fields.kind == .missing && row.fields.covered == .verbatim [1] && !row.established
-- S05 field-wise projection: two declarations differing only in covered operations make that
-- one field ambiguous while the agreeing closure and contexts stay reported verbatim, and the
-- conflicting row stays unadmitted (fail closed).
private def acquireDecl9 : GuaranteeDecl := { acquireDecl with covered := some [9] }
#guard (reportFor { setup with guarantees := [acquireDecl, acquireDecl9] }).guarantees.any
  fun row => row.declared.isNone && row.fields.covered == .ambiguous &&
    row.fields.closure == .verbatim [1] && row.fields.contexts == .verbatim [6] && !row.admitted
#guard reportFor { setup with guarantees := [acquireDecl, acquireDecl9] } ≠ reportFor setup
private def narrowDecl : GuaranteeDecl := { acquireDecl with kind := some .helperLocal }
#guard (reportFor { setup with guarantees := [narrowDecl] }).guarantees.map
  GuaranteeRow.established = [false, false, false, false]
#guard (reportFor { setup with helperScopes := [3] }).guarantees.length = 8
#guard (reportFor { setup with evidence := { setup.evidence with
  packages := [{ id := 7, revision := 2, authority := none }] } }).classes.map
  Combination.authority =
  [.unauthorized]
#guard
  let gap := { extended with authority := some .gap }
  let r := reportFor { setup with evidence.packages := [gap] }
  r.packages == [gap] && r.classes == [⟨.route 12, some (7, 2), none, .gap⟩]
#guard (reportFor { setup with
  evidence.packages := [extended], evidence.compatRecords := [extendedCompat] }).classes ==
  [⟨.route 12, some (7, 2), some (7, 2), .extension "c"⟩]
#guard (reportFor refused).scopes == [⟨12, some .asilB, some .asilB, true⟩]
#guard earlyClock none 1 == false && earlyClock (some 86399999999999) 1 &&
  !earlyClock (some 86400000000000) 1 && !earlyClock (some 86400000000001) 1
#guard (reportFor setup).coexistence = some false
private def adoptedReport := reportFor { setup with
  evidence := both, adopted := []
  statuses := [⟨setup.repository, "req~ssr-strict-declared-graph-finding-unadmitted~1", 1,
    some "Adopted"⟩] }
#guard adoptedReport.findings.all fun f => adoptedReport.items.any (·.sid == f.rule)
#guard adoptedReport.items.contains
  ⟨setup.repository, "req~ssr-strict-declared-graph-finding-unadmitted~1", 1, some "Adopted"⟩
#guard adoptedReport.items.contains
  ⟨setup.repository, "req~ssr-strict-declared-graph-finding-misused-helper~1", 1, some "Draft"⟩
#guard (reportFor { setup with
  evidence := both, adopted := ["req~ssr-strict-declared-graph-finding-unadmitted~1"] }).items ==
  (reportFor { setup with evidence := both }).items
#guard (prepare { setup with capacity := requiredCapacity setup }).written
#guard prepare { setup with capacity := requiredCapacity setup - 1 } = ⟨[], [(.setup, .storage)],
  none, none, []⟩
#guard rows (reportFor setup) ≤ requiredCapacity setup
#guard (prepare { setup with provider := 17 }).errors =
  [(.transport, .providerFailed 17 .providerSetter)]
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
-- S09 one traced take: TTL, protection and E2E decode each execute once, in order, and the
-- traced receipt is the plain take's receipt.
private def goodTrace := takeSampleTrace channel {} good (some 15) false
#guard goodTrace.2 = [.ttl, .protection, .e2eDecode]
#guard goodTrace.1.value = (takeNow good).value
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
    peer := .named "publisher.example",
    receiverConfigured := .name "publisher.example",
    peerConfigured := .name "publisher.example" }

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
#guard skipped.neverArrived = {}
#guard skipped.adoption = none
private def contended := (receive channel {} good (some 15) true).history
#guard (takeNow good contended).history.neverArrived = {}
#guard (takeNow (message (frame 4 [])) contended).history.neverArrived = {}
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

/-- A resynchronization run of another, older incarnation, one stamp per counter. -/
private def runOf (h : History) (incarnation : Nat) (cs : List Nat) : History :=
  cs.foldl (fun h c => recordStamp h ⟨incarnation, c⟩) h

-- This immediate restart adds no contribution. There is no earlier publication to retain.
private def restart := recordStamp atFour ⟨43, 1⟩
#guard restart.adoption = none
#guard restart.neverArrived = {} && restart.undelivered = .exact 0
#guard restart.restarts = .exact 1 && restart.resyncs = .exact 0
-- A genuine run adoption at counter 2^32 + 1 after two arrivals: the never-arrived count lands on
-- M = 2^32 - 1, which is saturated (never exact), beside a saturated not-delivered figure.
private def joinedHigh := recordStamp {} ⟨50, 0⟩
private def saturated := runOf joinedHigh 42 [2^32 - 1, 2^32, 2^32 + 1]
#guard saturated.adoption = some ⟨⟨42, 2^32 + 1⟩, .saturated, .saturated⟩
#guard saturated.neverArrived = { value := 2^32 - 1, saturated := true } &&
  saturated.undelivered = .saturated
#guard (runOf joinedHigh 42 [2^32 + 5, 2^32 + 6, 2^32 + 7]).neverArrived =
  { value := 2^32 - 1, saturated := true }
#guard saturated.evidence.uncertain.isEmpty && !saturated.evidence.overflow
-- The lost 42:0 arrival cannot affect the 40 prefix. A lost 40:0 does.
#guard (runOf (recordStamp contended ⟨42, 4⟩) 40 [1, 2, 3]).neverArrived = { value := 1 }
#guard (runOf (contend atFour ⟨40, 0⟩) 40 [1, 2, 3]).neverArrived = { incomplete := true }
#guard missingPrefix (recordStamp contended ⟨42, 4⟩) ⟨43, 0⟩ = .exact 0
#guard (runOf { atFour with evidence.seen := [⟨0, 41⟩] } 41 [2, 3, 4]).adoption =
  some ⟨⟨41, 4⟩, .exact 4, .exact 1⟩

-- SS11 uses every intermediate delivery. Five was consumed and has no late copy.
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

#guard figuresAdvance (.exact (2^32 - 3)) (.exact (2^32 - 2))
#guard figuresAdvance (.exact (2^32 - 2)) .saturated
#guard figuresAdvance .saturated .saturated
-- S07 boundary: `M - 1` is exact and landing on `M = 2^32 - 1` saturates.
#guard figure (2^32 - 2) = .exact (2^32 - 2) && figure (2^32 - 1) = .saturated
-- S07/W08 mixed sequence from seed `2^32 - 3`: +5 saturates, unknown keeps the capped count and
-- saturation while marking incomplete, and +2 changes nothing; an unsaturated control keeps its
-- known mass beside the incomplete flag.
private def seeded : CumulativeFigure := { value := 2^32 - 3 }
#guard seeded.add (.exact 5) = { value := 2^32 - 1, saturated := true }
#guard ((seeded.add (.exact 5)).add .unknown).add (.exact 2) =
  { value := 2^32 - 1, saturated := true, incomplete := true }
#guard ((({} : CumulativeFigure).add (.exact 3)).add .unknown).add (.exact 2) =
  { value := 5, incomplete := true }
#guard !(((seeded.add (.exact 5)).add .unknown).isExact)
#guard (recordStamp through68 ⟨42, 69⟩).evidence.uncertain == [⟨4, 42⟩]
#guard (runOf (recordStamp through68 ⟨42, 69⟩) 41 [1, 2, 3]).neverArrived =
  { value := 1 }

-- FG7 request control. The corresponding Publish late frame fills without delivery.
private def requestFull := Wires.Replay.judge .request (Wires.Replay.start 4) 68
private def requestFill := Wires.Replay.judge .request requestFull.window 30

#guard requestFull.gap
#guard requestFull.window.seenBitmap.toList.count false = 63
#guard requestFill.window.seenBitmap.toList.count false = 62
#guard requestFill.refusal = none
#guard pending (recordStamp atFour ⟨42, 68⟩) = 63
#guard pending (recordStamp (recordStamp atFour ⟨42, 68⟩) ⟨42, 30⟩) = 62

/-! ## Installed mixed traffic and autonomous cleanup -/

private def offer (who : Nat) (e : Envelope) (n := 0) (serial := 1) : Input :=
  .offer who e (some 15) ⟨10, serial, n⟩

private def traffic : List Input :=
  [offer 4 good, offer 8 corrupt, .take 0 (some 15) false,
   offer 8 good 1, offer 8 corrupt 2, .take 0 (some 15) false,
   .report ⟨⟨10, 12⟩, 1, 0⟩, .report ⟨⟨10, 12⟩, 1, 2⟩, .report ⟨⟨10, 12⟩, 1, 1⟩]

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
#guard (step pkg active (.offer 8 wrongSource (some 15) ⟨12, 1, 3⟩)).cost = 44
#guard (step pkg active
  (.offer 8 (message (frame 1 (List.replicate 9 0))) (some 15) ⟨12, 1, 3⟩)).cost = 10
#guard (step pkg active (.submit ticket)).cost = 12
#guard ((step pkg active (.forget ticket)).next.cells 0).stage = .forgotten
-- Only a labelled wait on the policy-named dependency 76 of the element's slot 0 is
-- admissible (waiting, charge kept). An unlabelled wait, a wait on another dependency, or any
-- wait after the policy's names are removed is an explicit contract failure, charge kept.
#guard approvedWaits graph = [(.element, 0, 76)]
#guard (step pkg returning (.complete ticket (.waits ⟨.element, 0, 76, false⟩))).status =
  some .waiting
#guard (step pkg returning (.complete ticket .blocked)).status = some .failed
#guard ((step pkg returning (.complete ticket .blocked)).next.cells 0).contractFailures = 1
#guard ((step pkg returning (.complete ticket .blocked)).next.cells 0).stage = .executing
#guard (step pkg returning (.complete ticket (.waits ⟨.element, 0, 75, false⟩))).status =
  some .failed
#guard (approvedWaits { graph with named := [] }) = []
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

private def push (e : Envelope) (wall : Option Nat) (n := 0) : Input :=
  .offer 8 e wall ⟨16, 1, n⟩
private def base : Receiver pushPkg := { instanceId := 1 }
private def stale := step pushPkg base (push good (some 16))
private def queued := run pushPkg base [push good (some 15)]

#guard stale.refusal = some .expired
#guard stale.next.binding.sample = none
#guard stale.next.monitor.serial = 0
#guard (step pushPkg queued (push good (some 16) 1)).next.binding.sample = some good
#guard (step pushPkg queued (.take 0 (some 16) false)).refusal = some .expired
#guard (install platform pushPkg pushPkg pushSetup 1).any fun r =>
  let state := run pushPkg r [push good (some 16), push newer (some 16)]
  let out := step pushPkg state (.take 0 (some 16) false)
  out.delivered == some 8 && out.next.losses (.other .expired) == 1 &&
    out.next.losses .newest == 0 && out.next.monitor.serial == 1
#guard (step pushPkg base (push wrongSource none)).refusal = some .undeclaredSource
#guard (step pushPkg base (push missing none)).refusal = some .clock
#guard (step pushPkg base (push otherFormat (some 16))).refusal = some .expired
#guard (step pushPkg queued (push missing none 1)).next.monitor = queued.monitor
#guard [missing, otherFormat].all fun e =>
  let out := step pushPkg base (push e (some 15))
  decide (out.refusal = some .unprotected ∧ out.loss = some .unprotected) &&
    out.next.losses .unprotected == 1 && out.next.losses .e2e == 0
#guard (run pushPkg base [push { good with payload := some #[], metadataBytes := 0 } (some 15),
  .take 0 (some 15) false]).losses .e2e = 1
#guard (step pushPkg queued (push newer (some 16) 1)).loss = some .newest
#guard (step pushPkg queued (push newer (some 16) 1)).next.monitor.serial = 2
#guard (step pushPkg queued (push newer (some 16) 1)).next.binding.sample = some good

private def evictPkg : Package :=
  let settings := { pushPkg.route.requested with dropOldest := true }
  { pushPkg with route := { pushPkg.route with requested := settings, offered := settings } }

private def evicted := run evictPkg { instanceId := 1 }
  [push good (some 15), push newer (some 16) 1]

#guard evicted.losses .oldest = 1
#guard evicted.losses .newest = 0
#guard evicted.binding.sample = some newer
#guard evicted.binding.acquired = 2
#guard evicted.binding.released = 1
#guard (step pkg active (.take 0 none false)).loss = none
#guard (step pkg active (.take 0 none false)).next.blockedPolls = 1

private def pullStale :=
  let q := step pkg initial (.offer 8 good (some 16) ⟨10, 1, 0⟩)
  step pkg q.next (.report ⟨⟨10, 20⟩, 1, 0⟩)
#guard pullStale.next.monitor.origin = 20
#guard pullStale.next.binding.sample = some good
#guard (step pkg pullStale.next (.take 0 (some 16) false)).refusal = some .expired
#guard
  let q := step pkg initial (.offer 8 good none ⟨0, 1, 0⟩)
  let out := step pkg q.next (.report ⟨⟨0, 25⟩, 1, 0⟩)
  q.next.monitor.serial == 0 && out.refusal.isNone && out.reporting == some ⟨true, false⟩ &&
    out.next.monitor.serial == 1 && out.next.monitor.origin == 25
-- A pull arrival recorded at 12 ends its band at 1062. A read at 1063 may be stale,
-- but a completed transport receive at 1063 is an ordered service point: it checks the gap and
-- publishes, independently of queue success and without recording an arrival, so the next read
-- at 1064 sees the miss. An unstamped take alone is only a sub-operation.
private def gap12 := run pkg initial
  [.offer 8 good (some 16) ⟨10, 1, 0⟩, .report ⟨⟨10, 12⟩, 1, 0⟩]
#guard gap12.monitor.origin = 12
#guard ((run pkg gap12 [.observe (.read 1063), .received 0 1063 (some 16) false,
  .observe (.read 1064)]).monitor.readout.map (·.value)) = some 1
#guard ((run pkg gap12 [.observe (.read 1063), .received 0 1063 (some 16) false,
  .observe (.read 1064)]).monitor.serial) = gap12.monitor.serial
#guard ((run pkg gap12 [.observe (.read 1063), .take 0 (some 16) false,
  .observe (.read 1064)]).monitor.readout.map (·.value)) = some 0
#guard
  let q := step pkg initial (.offer 8 good none ⟨20, 1, 0⟩)
  let bad := step pkg q.next (.report ⟨⟨20, 10⟩, 1, 0⟩)
  bad.refusal == some .arrivalReport && bad.next.monitor.serial == 0 &&
    bad.next.pendingReport 0 == some 20 && bad.next.binding == q.next.binding
#guard active.monitor.serial = 3
#guard active.binding.acquired = 3
#guard active.binding.released = 3
#guard [0, 1, 2].all fun n => (active.pendingReport n).isNone

-- Emit the overflow first. The earlier actual tick remains valid once, despite reordering.
#guard
  let q := step pkg initial (offer 8 good)
  let drop := step pkg q.next (.offer 8 newer (some 16) ⟨11, 1, 1⟩)
  let newest := step pkg drop.next (.report ⟨⟨11, 12⟩, 1, 1⟩)
  let old := step pkg newest.next (.report ⟨⟨10, 13⟩, 1, 0⟩)
  let repeatOld := step pkg old.next (.report ⟨⟨10, 14⟩, 1, 0⟩)
  drop.loss == some .newest && drop.next.monitor.serial == 0 &&
    newest.reporting == some ⟨false, false⟩ && newest.next.monitor.serial == 1 &&
    newest.next.monitor.origin == 12 && old.reporting == some ⟨false, true⟩ &&
    old.next.monitor.serial == 2 && old.next.monitor.origin == 13 &&
    old.next.binding.sample == some good && old.next.binding == drop.next.binding &&
    repeatOld.refusal == some .staleReport && repeatOld.next.monitor == old.next.monitor
#guard (run pkg active (scheduledInputs [⟨1061, 3, true⟩] 3
  ⟨1063, 1072, 1092, 1122⟩)).monitor.reacted = some 1122
#guard (reinstall platform pkg pkg setup active).isNone
#guard (reinstall platform pkg pkg setup pullStale.next).isNone
#guard (reinstall platform pkg pkg setup done).any fun fresh =>
  let second := run pkg fresh [offer 8 newer 0 fresh.instanceId,
    .report ⟨⟨10, 12⟩, fresh.instanceId, 0⟩, .take 0 (some 16) false]
  let old := step pkg second (.submit ticket)
  fresh.instanceId == 2 && decide (old.status = some .rejected) &&
    decide ((old.next.cells 0).stage = .held ∧ (old.next.cells 0).bytes = [8])

/-! ## Vertical composition boundary checks -/

-- Push skips preflight but charges the Data-ID authority. Pull performs full admission.
private def pushTakePlan := takePlan pushPkg queued 0 (some 15) false
private def pullQueued := (step pkg initial (offer 8 good)).next
private def pullTakePlan := takePlan pkg pullQueued 0 (some 15) false

#guard queued.binding.queued = some (.validatedPush good)
#guard AdmissionStage.preflight ∉ pushTakePlan.admissionStages
#guard pushTakePlan.metaExamined = 17 && good.idBytes = 17
#guard (step pushPkg queued (.take 0 (some 15) false)).cost = 65
#guard (step pushPkg queued (.take 0 (some 16) false)).cost = 48
#guard pushTakePlan.value = some 7
#guard (step pushPkg queued (.take 0 (some 15) false)).delivered = some 7
#guard pullQueued.binding.queued = some (.rawPull good)
#guard AdmissionStage.preflight ∈ pullTakePlan.admissionStages
#guard pullTakePlan.metaExamined = good.metadataWorkBytes
#guard pullTakePlan.value = some 7

-- typed checkChannel / installChecked / reinstallChecked preserve lower diagnostics.
private def noLocalityChannel : Channel := { channel with locality := .missing }
private def emptyAuthPublisher : Basics.UUri := { publisher with authorityName := "" }
private def anotherSender := publisherRelation { channel with source := withHost "other.example" }
#guard
  let c := { noLocalityChannel with additionalSenders := [anotherSender] }
  let p := { pkg with channel := c }
  match installChecked platform p p setup 1 with
  | .error (.channelRefused (.receivingPlanRefused iss)) =>
    iss.problem == .missingLocality && iss.origin == .receiver && iss.sendingRole.isNone &&
      iss.receivingRole == "protected-topic-receiver" &&
      iss.affectedSenders == [rawSource publisher, anotherSender.sender]
  | _ => false
private def badPeerChannel : Channel :=
  { channel with
    source := emptyAuthPublisher, locality := .named "a.example", peer := .explicitNone,
    receiverConfigured := .name "a.example", peerConfigured := .unconfigured }
private def badAccessMemory : Access := { memory with readerRegion := 22 }
private def badAccessPlatform : Boundaries :=
  { fresh := fun region n => decide (region = 22 ∧ n ≥ 1),
    transport := fun ctx a => decide (ctx = 6 ∧ a = badAccessMemory),
    placed := fun region n size => decide (region = 22 ∧ n = 2 ∧ size = 40),
    execution := fun ctx c => decide (ctx = 6 ∧ c = pkg.costs) }

#guard (installChecked platform pkg pkg setup 1).isOk
#guard (installChecked platform pkg pkg setup 1).toOption.isSome ==
  (install platform pkg pkg setup 1).isSome
#guard match checkChannel noLocalityChannel with
  | .error (.receivingPlanRefused iss) =>
      iss.receivingRole == "protected-topic-receiver" && iss.sendingRole.isNone &&
        iss.problem == .missingLocality && iss.affectedSenders == [rawSource publisher]
  | _ => false
#guard match installChecked platform { pkg with channel := noLocalityChannel }
    { pkg with channel := noLocalityChannel } setup 1 with
  | .error (.channelRefused (.receivingPlanRefused iss)) =>
      iss.receivingRole == "protected-topic-receiver" && iss.problem == .missingLocality &&
        iss.origin == .receiver && iss.affectedSenders == [rawSource publisher]
  | _ => false
#guard match checkChannel badPeerChannel with
  | .error (.receivingPlanRefused iss) =>
      iss.receivingRole == "protected-topic-receiver" &&
        iss.sendingRole == some "publisher" && iss.problem == .localityConflict
  | _ => false
#guard match installChecked badAccessPlatform { pkg with memory := badAccessMemory }
    { pkg with memory := badAccessMemory } setup 1 with
  | .error (.accessRefused 8 (some .qm) (some .b)) => true
  | _ => false
#guard match reinstallChecked platform pkg pkg setup active with
  | .error (.reinstallNotQuiescent false) => true
  | _ => false
#guard match reinstallChecked platform pkg pkg setup pullStale.next with
  | .error (.reinstallNotQuiescent true) => true
  | _ => false
#guard (reinstallChecked platform pkg pkg setup done).isOk

-- bounded raw metadata work across both acceptance and refusal paths.
private def validTraceparent : String :=
  "00-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01"
private def oversizedMeta : Envelope :=
  { good with attributes :=
      { good.attributes with traceparent := some (String.ofList (List.replicate 200 'a')) } }
private def shortMeta : Envelope := good
private def longerMeta : Envelope :=
  { good with attributes := { good.attributes with traceparent := some validTraceparent } }

#guard preflight channel oversizedMeta = some .oversized
#guard (step pushPkg base (push oversizedMeta (some 15))).refusal = some .oversized
#guard (step pushPkg base (push oversizedMeta (some 15))).cost =
  charge pushPkg.costs ⟨0, 0, 0⟩
#guard (step pushPkg base (push shortMeta (some 15))).cost <
  (step pushPkg base (push longerMeta (some 15))).cost
#guard (step pushPkg base (push longerMeta (some 15))).cost ≤ worst pushPkg
#guard (step pushPkg base (push shortMeta (some 16))).refusal = some .expired
#guard (step pushPkg base (push longerMeta (some 16))).refusal = some .expired
#guard (step pushPkg base (push shortMeta (some 16))).cost <
  (step pushPkg base (push longerMeta (some 16))).cost
#guard (step pushPkg base (push longerMeta (some 16))).cost ≤ worst pushPkg

/-! ## Additional safety checks

Each counterexample is replayed against the fixed model and must now be defeated. -/

-- Active-mode preflight shortage leaves zero builds, no report and one storage cause.
private def shortage : Setup := { setup with capacity := 0, evidence := { strict with acks := [] } }
#guard prepare shortage = ⟨[], [(.setup, .storage)], none, none, []⟩
#guard advance (.init 0) (.enter 0 shortage) =
  (.init 1, some ⟨.setup, .storage, none, .setter .reportCapacity, []⟩)
#guard prepare { shortage with capacity := requiredCapacity shortage - 1 } =
  ⟨[], [(.setup, .storage)], none, none, []⟩
#guard (prepare { shortage with capacity := requiredCapacity shortage }).stored.any fun r =>
  r = reportFor shortage && !r.findings.isEmpty && !r.refusals.isEmpty
#guard (prepare { shortage with mode := .off }).report.isNone
#guard
  let off := { setup with mode := .off, capacity := 0 }
  let out := prepare off
  0 < requiredCapacity off && out.builds.length == 1 && out.errors.isEmpty &&
    out.report.isNone && out.stored.isNone
-- At C storage succeeds in each active mode, even on mandatory provider refusal.
#guard [Mode.report, .enforce, .locked].all fun m =>
  let s := { refused with mode := m }
  let c := requiredCapacity s
  let out := prepare { s with capacity := c }
  prepare { s with capacity := c - 1 } == ⟨[], [(.setup, .storage)], none, none, []⟩ &&
    out.errors == [(.transport, .providerFailed refused.provider .providerSetter)] &&
    out.builds.length == 1 &&
    out.stored == out.report && out.stored.any fun r =>
      r == reportFor s && rows r ≤ c && r.refusals == out.errors

-- R2-SAF-03 (Q191): dual recovery + throughput claims surface both named refusals while keeping
-- recovery as the primary control cause, and fit requiredCapacity.
private def dualRoute : Route := { route with recovery := some 10, throughput := some 4 }
private def dualSetup : Setup := { setup with mode := .report, routes := [dualRoute] }
#guard buildErrors dualSetup = [(.route 12, .recovery 10), (.route 12, .throughput 4)]
#guard advance (.init 0) (.enter 0 dualSetup) =
  (.init 1, some ⟨.route 12, .recovery 10, none, .setter .claimSupport, []⟩)
#guard rows (reportFor dualSetup) ≤ requiredCapacity dualSetup
-- R2-SAF-06 (Cov-4:A05/A06): advance preserves route 12, provider identity, and distinguishes
-- report-capacity shortage from physical placement failure.
#guard advance (.init 0) (.enter 0 { setup with routes := [zeroDepth] }) =
  (.init 1, some ⟨.route 12, .depth, none, .setter .queueDepth, []⟩)
#guard advance (.init 0) (.enter 0 { setup with provider := 17 }) =
  (.init 1, some ⟨.transport, .providerFailed 17 .providerSetter, some 17,
    .setter .clockProvider, []⟩)
#guard advance (.init 0) (.enter 0 { setup with placed := false }) =
  (.init 1, some ⟨.transport, .storage, none, .nonSetter .placementFailed, []⟩)
#guard (advance (.init 0) (.enter 0 shortage)).2 ≠
  (advance (.init 0) (.enter 0 { setup with placed := false })).2

-- W0C-SAF-02 (DMC2-A07): strict-build lock refuses Off (even at capacity 0), Report, and explicit
-- Enforce across prepare, advance, enterGroup, install, and installChecked, while admitting
-- Locked and keeping unlocked defaults invariant.
#guard [Mode.off, .report, .enforce].all fun m =>
  let s := { setup with locked := true, mode := m, capacity := if m == .off then 0 else 4096 }
  let g : GroupCall := ⟨m, [⟨1, 1, 1, s⟩], [], 4096, setup.repository, setup.statuses⟩
  let out := enterGroup g
  (prepare s).errors == [(.setup, .policy strictLockFinding)] &&
    (m != .off || (prepare s).builds.isEmpty) &&
    advance (.init 0) (.enter 0 s) ==
      (.init 1, some ⟨.setup, .policy strictLockFinding, none,
        .setter (.policy "req~ssr-strict-lock-deployment-data-refused~1"), []⟩) &&
    !out.success &&
    (out.outcomes.all fun o => match o.phase with | .running _ => false | _ => true) &&
    (install platform pkg pkg s 1).isNone &&
    match installChecked platform pkg pkg s 1 with
    | .error (.setupRefused errs) => errs == [(.setup, .policy strictLockFinding)]
    | _ => false
#guard
  let lockedOk := setup.withSelection .locked
  let g : GroupCall := ⟨.locked, [⟨1, 1, 1, lockedOk⟩], [], 4096,
    setup.repository, setup.statuses⟩
  lockedOk.locked && lockedOk.mode == .locked && (prepare lockedOk).errors.isEmpty &&
    advance (.init 0) (.enter 0 lockedOk) == (.running [route], none) &&
    (enterGroup g).success && (install platform pkg pkg lockedOk 1).isSome

-- W0C-SAF-04 (DMC2-A03): refused initialization completes one pre-established disposition per
-- owned resource on the refusing path (Returned, Destroyed, Retained) while leaving unowned /
-- already-transferred resources untouched; stale token stays refused with empty dispositions,
-- and fresh token recomputes everything from scratch.
private def trackedResources : List SetupResource :=
  [ ⟨10, .returned, true, false⟩,
    ⟨11, .destroyed, true, false⟩,
    ⟨12, .retained, true, true⟩,
    ⟨13, .destroyed, false, false⟩ ]

#guard
  let bad := { refused with ownedResources := trackedResources }
  let res := advance (.init 1) (.enter 1 bad)
  let expected : List DispositionRecord :=
    [ ⟨10, .returned, true, false, false⟩,
      ⟨11, .destroyed, true, false, false⟩,
      ⟨12, .retained, true, false, false⟩ ]
  trackedResources.all SetupResource.lawfulDisposition &&
    res == (.init 2, some ⟨.transport, .providerFailed refused.provider .providerSetter,
      some refused.provider, .setter .clockProvider, expected⟩) &&
    unaccountedOwned trackedResources expected == [] &&
    dispositionCount 11 expected == 1 && dispositionCount 13 expected == 0 &&
    advance res.1 (.enter 1 setup) ==
      (.init 2, some ⟨.setup, .consumed, none, .nonSetter .handleConsumed, []⟩) &&
    advance res.1 (.enter 2 setup) == (.running [route], none) &&
    (prepare { setup with ownedResources := trackedResources }).dispositions == []

-- W0C-SAF-05 (DMC2-A04 / DEEP-32:F-L-01): element actions never unfreeze a running or safe-stop
-- member; an unterminated participant leaves `wholeDomainEnded = false`; whole-domain restart
-- requires an external-supervisor `SupervisorDomainEnd` witness with fresh incarnation & tokens.
#guard
  let g1 := groupElementStep endedGroup 0 (.enter 0 setup)
  let g2 := groupElementStep g1 1 .traffic
  let liveDomain : ResetDomain := ⟨1, 0, endedGroup, [⟨1, true⟩, ⟨2, false⟩], [1, 4]⟩
  g1 == endedGroup && g2 == endedGroup &&
    liveDomain.wholeDomainEnded == false &&
    endedGroupEvidence.domain.wholeDomainEnded == true &&
    restartGroup endedGroup endedGroupEvidence == [.init 5, .init 5]

-- W0C2-SAF-01 (EC6 / Opus F-02): custom platform naming no contract-test evidence records a
-- forbidden finding in Report without refusing, refuses in Enforce and Locked across prepare,
-- advance, enterGroup, install, and installChecked, admits when named evidence is supplied, and
-- leaves non-custom findingBound/requiredCapacity unchanged.
#guard
  let sOff := { setup with mode := .off, customPlatform := true }
  let sRep := { setup with mode := .report, customPlatform := true }
  let sEnf := { setup with mode := .enforce, customPlatform := true }
  let sLock := { setup with mode := .locked, customPlatform := true }
  let sOk : Setup :=
    { setup with mode := .locked, customPlatform := true,
                 customEvidence := some "plat-contract-v1" }
  let gLock : GroupCall := ⟨.locked, [⟨1, 1, 1, sLock⟩], [], 8192, setup.repository, setup.statuses⟩
  let gOk : GroupCall := ⟨.locked, [⟨1, 1, 1, sOk⟩], [], 8192, setup.repository, setup.statuses⟩
  let key : CheckKey := (.setup, "req~ssr-strict-rule-custom-platform~1")
  (prepare sOff).errors.isEmpty && (allFindings sOff).isEmpty &&
    (prepare sRep).errors.isEmpty &&
    (reportFor sRep).findings.contains customPlatformFinding &&
    (reportFor sRep).checks.contains ⟨key, .failed, [customPlatformFinding]⟩ &&
    (prepare sEnf).errors == [(.setup, .policy customPlatformFinding)] &&
    (prepare sLock).errors == [(.setup, .policy customPlatformFinding)] &&
    advance (.init 0) (.enter 0 sLock) ==
      (.init 1, some ⟨.setup, .policy customPlatformFinding, none,
        .setter (.policy "req~ssr-strict-rule-custom-platform~1"), []⟩) &&
    !(enterGroup gLock).success &&
    (install platform pkg pkg sLock 1).isNone &&
    (match installChecked platform pkg pkg sLock 1 with
     | .error (.setupRefused errs) => errs == [(.setup, .policy customPlatformFinding)]
     | _ => false) &&
    (prepare sOk).errors.isEmpty &&
    (enterGroup gOk).success &&
    (reportFor sOk).checks.contains ⟨key, .passed, []⟩ &&
    (install platform pkg pkg sOk 1).isSome &&
    findingBound setup == findingBound { setup with customEvidence := some "ignored" } &&
    requiredCapacity setup == requiredCapacity { setup with customEvidence := some "ignored" }

-- W0C2-SAF-03 (D22-04 / Opus F-04): providers 4 vs 5 with unreadable wall clock produce distinct
-- errors across all four modes through coreErrors, prepare, enterGroup, advance, and
-- installChecked; unreadability stays distinct from provider-check failure; both setter and
-- non-setter diagnosis alternatives are supported.
#guard [Mode.off, .report, .enforce, .locked].all fun m =>
  let s4 : Setup := { setup with mode := m, provider := 4, utcNs := none,
                                 check := ⟨4, setup.contract, true⟩ }
  let s5 : Setup := { setup with mode := m, provider := 5, utcNs := none,
                                 check := ⟨5, setup.contract, true⟩ }
  let f4 : Setup := { setup with mode := m, provider := 4,
                                 check := ⟨4, setup.contract, false⟩ }
  let errOf : Except InstallError (Receiver pkg) → Option InstallError
    | .error e => some e
    | .ok _ => none
  let r4 := errOf (installChecked platform pkg pkg s4 1)
  let r5 := errOf (installChecked platform pkg pkg s5 1)
  let rf4 := errOf (installChecked platform pkg pkg f4 1)
  coreErrors s4 == [(.transport, .clocks 4 .nonSetter)] &&
    coreErrors s5 == [(.transport, .clocks 5 .nonSetter)] &&
    r4 == some (.setupRefused [(.transport, .clocks 4 .nonSetter)]) &&
    r5 == some (.setupRefused [(.transport, .clocks 5 .nonSetter)]) &&
    r4 != r5 &&
    rf4 == some (.setupRefused [(.transport, .providerFailed 4 .providerSetter)]) &&
    r4 != rf4 &&
    advance (.init 0) (.enter 0 { s5 with clockReadDiagnosis := .providerSetter }) ==
      (.init 1, some ⟨.transport, .clocks 5 .providerSetter, some 5,
        .setter .clockProvider, []⟩)

-- W0C2-SAF-02 (D22-03 / Opus F-01 + F-03): seven distinct-cause guards (one per QoS field)
-- proving every QoS capability mismatch produces a distinct named `Cause.qosMismatch` through
-- `ordinary`, `prepare`, `advance`, and `installChecked` while leaving nullary `Cause.capability`
-- and governed `enterGroup` byte-identical.
private def qosMismatchOk (r : Route) (field : QoSSetting) : Bool :=
  let s : Setup := { setup with routes := [r] }
  let errOf : Except InstallError (Receiver pkg) → Option InstallError
    | .error e => some e
    | .ok _ => none
  ordinary r setup.evidence == some (.qosMismatch [field]) &&
    (prepare s).errors == [(.route 12, .qosMismatch [field])] &&
    advance (.init 0) (.enter 0 s) ==
      (.init 1, some ⟨.route 12, .qosMismatch [field], none,
        .setter (.qosSettings [field]), []⟩) &&
    errOf (installChecked platform pkg pkg s 1) ==
      some (.setupRefused [(.route 12, .qosMismatch [field])])

#guard qosMismatchOk { route with requested := { qos with depth := 2 } } .depth
#guard qosMismatchOk { route with requested := { qos with priority := .cs5 } } .priority
#guard qosMismatchOk { route with requested := { qos with reliable := false } } .reliable
#guard qosMismatchOk { route with requested := { qos with history := 1 } } .history
#guard qosMismatchOk { route with requested := { qos with dropOldest := true } } .dropOldest
#guard qosMismatchOk
  { route with requested := { qos with timing := some { timing with deadline := 1025 } } } .timing
#guard qosMismatchOk
  { route with requested := { qos with timing := none, eventOnly := true },
               offered := { qos with timing := none, eventOnly := false },
               finite := none, detector := false } .eventOnly
#guard
  let allSeven : List (Route × QoSSetting) :=
    [({ route with requested := { qos with depth := 2 } }, .depth),
     ({ route with requested := { qos with priority := .cs5 } }, .priority),
     ({ route with requested := { qos with reliable := false } }, .reliable),
     ({ route with requested := { qos with history := 1 } }, .history),
     ({ route with requested := { qos with dropOldest := true } }, .dropOldest),
     ({ route with requested := { qos with timing := some { timing with deadline := 1025 } } },
       .timing),
     ({ route with requested := { qos with timing := none, eventOnly := true },
                   offered := { qos with timing := none, eventOnly := false },
                   finite := none, detector := false }, .eventOnly)]
  let errs := allSeven.map fun (r, _) => (prepare { setup with routes := [r] }).errors
  let mixed : GroupCall :=
    ⟨.locked, [⟨1, 1, 1, { setup with mode := .report }⟩], [], 4096,
      setup.repository, setup.statuses⟩
  errs.eraseDups.length == 7 && (enterGroup mixed).preflight == some .capability

-- A deadline endpoint without J or a local budget cannot escape the route budget.
private def q2 : QoS := { qos with timing := some { timing with publication := none } }
private def second : Route :=
  { route with key := 20, budget := none, requested := q2, offered := q2 }
#guard (prepare { setup with routes := [route, second] }).errors.length = 1
#guard (prepare { setup with routes := [route, second] }).errors =
  (prepare { setup with routes := [second, route] }).errors
#guard (budgetFindings .locked [route, second]).map (·.endpoints.map EndpointBound.key) = [[20]]
#guard (budgetFindings .locked [route, second]).map Finding.budget = [some 1134]
#guard (budgetFindings .locked [route, second]).all fun f =>
  f.endpoints = [⟨20, 1024, 24, 2, none, none, 1⟩]
-- Both failing endpoints, an over-budget one and an unbounded one, appear in one finding.
#guard (budgetFindings .enforce [{ route with budget := some 1 }, second]).map
  (·.endpoints.map fun b => (b.key, b.bound)) = [[(19, some 1084), (20, none)]]
#guard budgetFindings .enforce [{ route with budget := some 1 }] ≠
  budgetFindings .enforce [{ route with budget := some 2, key := 20 }]
#guard (prepare { setup with mode := .report, routes := [route, second] }).errors = []
#guard (prepare { setup with mode := .report, routes := [route, second] }).report.any fun r =>
  r.findings.any (·.rule == "req~ssr-detection-bound-reported~2")
#guard budgetFindings .off [route, second] = []
-- Equality passes and a deadline-less endpoint contributes nothing.
#guard budgetFindings .locked [{ route with budget := some 1084 }] = []
private def q3 : QoS := { q2 with timing := none, eventOnly := true }
private def eventOnly : Route := { second with requested := q3, offered := q3 }
#guard budgetFindings .locked [route, eventOnly] = []

-- Compare the same endpoint bound in physical units across two tick scales.
private def doubleTick : Route :=
  let settings := { qos with timing := some { timing with clock.nsPerTick := 2 } }
  { second with requested := settings, offered := settings }
#guard budgetFindings .locked [{ route with budget := some 2168 }, doubleTick] = []
#guard (budgetFindings .locked [doubleTick, { route with budget := some 2167 }]).map
  (·.endpoints) = [[⟨20, 1024, 24, 2, some 10, some 1084, 2⟩]]
#guard modes.all fun m =>
  let tight := { route with budget := some 1 }
  let out := buildRoute m tight setup.evidence
  let f : Finding :=
    { subject := .route 12, severity := .forbidden, fix := "Establish a fitting bound",
      rule := if m == .report then "req~ssr-detection-bound-reported~2"
              else "req~ssr-detection-bound-refused~2",
      endpoints := [⟨19, 1024, 24, 2, some 10, some 1084, 1⟩], budget := some 1 }
  out.findings == (if m == .off then [] else [f]) &&
    out.error == (if m == .enforce || m == .locked then some (.policy f) else none)

-- A claim backed by an uninstalled configuration revision is refused in every mode.
private def staleSupport : ClaimSupport :=
  { route.timingSupport with configuration := .given (.package 7 99) }
private def staleRoute : Route := { route with timingSupport := staleSupport }
private def stalePkg : Package := { pkg with route := staleRoute }
#guard modes.all fun m => (buildRoute m staleRoute setup.evidence).error =
  some (.unestablished .timing (.uninstalled (.package 7 99)))
#guard !(installChecked platform stalePkg stalePkg { setup with routes := [staleRoute] } 1).isOk
#guard !(prepare { setup with routes := [staleRoute] }).errors.isEmpty

-- Three-way revision status independent of validity, request outcomes that include
-- shared refusals, and a report obligation that rejects erased content.
private def badAcks : List Ack :=
  [{ ack with reference := "" }, { ack with revision := 1 }, { ack with revision := 3 }]
private def badAck : Evidence := { strict with acks := badAcks }
#guard (ackRows [route] badAck).map (·.status) = [.current, .stale, .unmatched]
#guard (ackRows [route] badAck).map (·.valid) = [false, true, true]
#guard (ackRows [route] { badAck with issues := [] }).map (·.status) =
  [.unmatched, .unmatched, .unmatched]
-- Unique-target resolution: two active deviations with one identity are unmatched.
#guard (ackRows [route] { badAck with issues := [deviation, deviation] }).map (·.status) =
  [.unmatched, .unmatched, .unmatched]
private def q4 : QoS := { q2 with reliable := false }
private def unreliable : Route := { second with requested := q4, offered := q4 }
private def conflicted : Setup := { setup with routes := [route, unreliable] }
#guard (prepare conflicted).stored.any fun r =>
  (r.refusals.contains (.route 12, .conflict .reliability)) && r.claims.length = 4 &&
    r.claims.all fun c => !c.admitted
-- A required and established guarantee on a refused route reports `(true, true, false)`.
#guard (reportFor { conflicted with guarantees := [acquireDecl] }).guarantees.any fun row =>
  row.required && row.established && !row.admitted
private def auditCase : Setup := { shortage with capacity := 4096 }
private def auditReport : Report := reportFor auditCase
private def noFind : Report := { auditReport with findings := [] }
#guard !(reportFor auditCase).findings.isEmpty && !(reportFor auditCase).refusals.isEmpty
example : ¬ ReportObligation auditCase noFind :=
  erased_findings_fail auditCase noFind (by decide +kernel) (by simp [noFind])

-- Omit a clean check or a compulsory duty while preserving every other row.
private def cleanReport := reportFor setup
#guard cleanReport.checks.head?.any (·.outcome == .passed) && !cleanReport.duties.isEmpty
example : ¬ ReportObligation setup { cleanReport with checks := cleanReport.checks.tail } := by
  intro h
  have eq := congrArg (fun r => r.checks.length) (report_obligation_unique _ _ h)
  exact (by decide +kernel : (cleanReport.checks.tail).length ≠ cleanReport.checks.length) eq
example : ¬ ReportObligation setup { cleanReport with duties := cleanReport.duties.tail } := by
  intro h
  have eq := congrArg (fun r => r.duties.length) (report_obligation_unique _ _ h)
  exact (by decide +kernel : cleanReport.duties.tail.length ≠ cleanReport.duties.length) eq

-- Join and immediate restart are not adoptions. A genuine run adoption counts.
private def joined : History := recordStamp {} ⟨42, 4⟩
private def restarted : History := recordStamp joined ⟨43, 1⟩
example : joined.neverArrived = {} ∧ joined.adoption = none := by decide
#guard restarted.undelivered = .exact 0 && restarted.neverArrived = {} &&
  restarted.adoption.isNone && restarted.resyncs = .exact 0
private def recovered : History := runOf joined 40 [0, 1, 2]
#guard recovered.resyncs = .exact 1 && recovered.adoption.any (fun a =>
  a.undelivered == .exact 2 && a.missing == .exact 0)
#guard recovered.undelivered = .exact 2 && recovered.neverArrived = {}

-- At limit one, a single predecessor makes the missing figure one below saturation.
private def recordOne (h : History) (s : Stamp) := remember h s (replay true 1 h.ref s)
private def edgeAdoption := recordOne (recordOne joined ⟨40, 2^32 - 2⟩) ⟨40, 2^32 - 1⟩
#guard edgeAdoption.adoption == some ⟨⟨40, 2^32 - 1⟩, .saturated, .exact (2^32 - 2)⟩ &&
  edgeAdoption.undelivered == .saturated && edgeAdoption.neverArrived == { value := 2^32 - 2 }
#guard
  let next := recordOne edgeAdoption ⟨43, 0⟩
  next.restarts == .exact 1 && next.resyncs == .exact 1 &&
    next.adoption == edgeAdoption.adoption && next.undelivered == edgeAdoption.undelivered &&
    next.neverArrived == edgeAdoption.neverArrived
-- Losing a duplicate leaves proof of that counter. Losing its only copy does not.
#guard
  let h := recordStamp joined ⟨40, 0⟩
  let dup := runOf (contend h ⟨40, 0⟩) 40 [2, 3]
  let lost := runOf (contend h ⟨40, 1⟩) 40 [2, 3]
  dup.adoption == some ⟨⟨40, 3⟩, .exact 3, .exact 1⟩ &&
    lost.adoption == some ⟨⟨40, 3⟩, .exact 3, .unknown⟩ && lost.neverArrived.incomplete

-- Text is charged by UTF-8 bytes, so the 180-byte string hits the size gate.
private def utf : String := String.ofList (List.replicate 60 '海')
private def multi : Envelope := { good with attributes := { attrs with traceparent := some utf } }
#guard utf.utf8ByteSize = 180 && multi.metadataWorkBytes = 197
#guard preflight channel multi = some .oversized
#guard (step pkg { instanceId := 1 }
  (.offer 8 multi (some 10) ⟨10, 1, 0⟩)).next.binding.queued.isNone

/-! ## Additional safety checks -/

-- Shared peer-death and peer-restart work with a heap-class-none route
-- (`req~ssr-allocating-drop-ends-value~3`, `req~ssr-allocating-drop-route-path~2`,
-- `req~ssr-destruction-on-later-route-op~2`, `req~ssr-destruction-inline-permitted~2`,
-- `req~ssr-nonwaiting-drop-ineligible-context-handoff~2`,
-- `req~ssr-peer-failure-no-shared-work-release~1`,
-- `req~ssr-peer-restart-no-shared-work-release~1`,
-- `req~ssr-async-unisolatable-refused~3`, `req~ssr-async-unisolatable-refused-layer~4`):
-- On a non-waiting route, heap-releasing drops go to the release service while proven zero-heap
-- drops stay eligible inline; on a waiting-tolerant route, EVERY drop in shared peer-death or
-- peer-restart work (both heap-freeing and zero-heap) defers to a later eligible same-route op.
#guard inlinePermitted true true true (.peerFailureSharedHeapNone .peerDeath) == false
#guard inlinePermitted true true false (.peerFailureSharedHeapNone .peerDeath) == true
#guard mustHandoffToReleaseService true true (.peerFailureSharedHeapNone .peerDeath) == true
#guard inlinePermitted true true true (.peerFailureSharedHeapNone .peerRestart) == false
#guard inlinePermitted true true false (.peerFailureSharedHeapNone .peerRestart) == true
#guard mustHandoffToReleaseService true true (.peerFailureSharedHeapNone .peerRestart) == true
#guard selectEndingPath false false true (.peerFailureSharedHeapNone .peerDeath) ==
  .laterSameRouteOp
#guard selectEndingPath false true false (.peerFailureSharedHeapNone .peerDeath) ==
  .laterSameRouteOp
#guard selectEndingPath false false true (.peerFailureSharedHeapNone .peerRestart) ==
  .laterSameRouteOp
#guard selectEndingPath false true false (.peerFailureSharedHeapNone .peerRestart) ==
  .laterSameRouteOp
#guard selectEndingPath false false true .eligible == .inlinePath
#guard selectEndingPath true true true (.peerFailureSharedHeapNone .peerDeath) == .releaseService
#guard selectEndingPath true true false (.peerFailureSharedHeapNone .peerDeath) == .inlinePath
#guard selectEndingPath true true true (.peerFailureSharedHeapNone .peerRestart) == .releaseService
#guard selectEndingPath true true false (.peerFailureSharedHeapNone .peerRestart) == .inlinePath
#guard asyncCompositionAdmitted [.mandatoryReleaseService .leaseDrop true] false == false
#guard asyncCompositionAdmitted [.mandatoryReleaseService .nonDropTransition true] false == false
#guard asyncCompositionAdmitted [.mandatoryReleaseService .nonDropTransition true] true == true

-- (`req~ssr-strict-report-routes-ending-paths~2`): 3-way absence distinct from
-- `inapplicable` and preserved verbatim in the compliance report.
private def endingRoutes : List Route :=
  [ { route with
      routeId := 1, key := 1
      endingSources := ⟨some (some (.declared 7)), none⟩, endingContext := some (7, .eligible) },
    { route with routeId := 2, key := 2, ownedValues := false },
    { route with routeId := 3, key := 3, endingSources := ⟨some none, none⟩ },
    { route with routeId := 4, key := 4, endingSources := ⟨none, some none⟩ },
    { route with routeId := 5, key := 5, endingSources := ⟨none, none⟩ } ]
#guard (reportFor { auditCase with routes := endingRoutes }).endingPaths ==
  [ (1, .given (.declared 7)), (2, .given .inapplicable),
    (3, .absent .undeclared), (4, .absent .missing), (5, .absent .unavailable) ]

-- (`req~ssr-strict-report-ack-target-resolution~1`): record-level precedence order:
-- `multiTarget` beats `sourceCollision` and `zeroTargets`; then `missing`; then the active-match
-- count after source qualification (`0` `zeroTargets`, `1` `resolved`, `> 1` `sourceCollision`).
private def partDev : Issue :=
  { source := .part 1 1, id := 9, revision := 2, qualifier := none, failure := false }
private def pkgDev : Issue :=
  { source := .package 2 1, id := 9, revision := 2, qualifier := none, failure := false }
private def collEv : Evidence := { issues := [partDev, pkgDev] }
private def baseAck : Ack :=
  { source := .part 1 1, id := 9, revision := 2, reference := "R", approver := "A", date := "D" }
#guard resolveAckTarget collEv { baseAck with suppliedIds := some [(none, 9), (none, 99)] } ==
  .multiTarget
#guard resolveAckTarget collEv { baseAck with suppliedIds := some [] } == .missing
#guard resolveAckTarget collEv { baseAck with suppliedIds := some [(none, 9)] } == .sourceCollision
#guard resolveAckTarget collEv { baseAck with suppliedIds := some [(none, 99)] } == .zeroTargets
#guard resolveAckTarget collEv { baseAck with suppliedIds := some [(some (.part 1 1), 9)] } ==
  .resolved

-- (`req~ssr-strict-report-ack-target-resolution~1`,
-- `req~ssr-strict-report-ack-freshness~3`): unqualified `(DEV-7, 4)` against three same-category
-- part records (binding, wire, provider) and no package match is a `sourceCollision` in both
-- declaration orders, with status `unmatched`; a source-qualified control resolves uniquely.
private def dev7 (part : Nat) : Issue :=
  { source := .part part 1, id := 7, revision := 4, qualifier := none, failure := false }
private def threePartEv : Evidence := { issues := [dev7 10, dev7 20, dev7 30] }
private def threePartRevEv : Evidence := { issues := [dev7 30, dev7 10, dev7 20] }
private def dev7Ack : Ack :=
  { baseAck with id := 7, revision := 4, suppliedIds := some [(none, 7)] }
#guard resolveAckTarget threePartEv dev7Ack == .sourceCollision
#guard resolveAckTarget threePartRevEv dev7Ack == .sourceCollision
#guard ackStatus threePartEv dev7Ack == .unmatched
#guard resolveAckTarget threePartEv { dev7Ack with suppliedIds := some [(some (.part 20 1), 7)] } ==
  .resolved
#guard ackStatus threePartEv { dev7Ack with suppliedIds := some [(some (.part 20 1), 7)] } ==
  .current

-- (`req~ssr-strict-report-routes-ending-paths~2`): `undeclared` takes precedence over
-- `missing` whenever the present setup record omits the ending path.
#guard endingPathField { setup := some none, report := some none } == .absent .undeclared
#guard endingPathField { setup := none, report := some none } == .absent .missing
#guard endingPathField { setup := none, report := none } == .absent .unavailable
#guard endingPathField { setup := some (some (.declared 7)), report := none } ==
  .given (.declared 7)

-- (`req~ssr-qos-neither-asil-refusal-forbidden~1`): ASIL non-detector receive route
-- declaring neither deadline nor `event_only` produces a `forbidden` finding (refused in
-- Enforce/Locked, reported without refusal in Report, admitted in Off).
private def neitherRoute : Route :=
  { route with requested := { route.requested with timing := none, eventOnly := false },
               offered := { route.offered with timing := none, eventOnly := false },
               detector := false }
-- Vary only the deadline choice. Keep the package and both claim certificates installed.
private def neitherFinding (rule : String) : Finding :=
  { subject := .route 12, severity := .forbidden, rule, keys := [19],
    fix := "Declare a deadline or event_only() for every listed endpoint" }

#guard modes.all fun m =>
  let ok := buildRoute m route setup.evidence
  ok.error.isNone && ok.findings.isEmpty
#guard modes.all fun m =>
  let fixed := { neitherRoute with requested.eventOnly := true, offered.eventOnly := true }
  let out := buildRoute m fixed setup.evidence
  out.error.isNone && out.findings.isEmpty
#guard [Mode.enforce, .locked].all fun m =>
  let out := buildRoute m neitherRoute setup.evidence
  let expected := neitherFinding "req~ssr-qos-neither-asil-refused~2"
  out.error == some (.policy expected) && out.findings == [expected] &&
    expected.requirements.contains "req~ssr-qos-neither-asil-refusal-forbidden~1"
#guard
  let out := buildRoute .report neitherRoute setup.evidence
  out.error.isNone && out.findings == [neitherFinding "req~ssr-qos-neither-asil-reported~2"]
#guard
  let out := buildRoute .off neitherRoute setup.evidence
  out.error.isNone && out.findings.isEmpty

-- `req~ssr-bound-work-iterations~4`, `req~ssr-wait-returns~5`,
-- `req~ssr-wait-wake-pass-limit-time-only~1`, `req~ssr-wait-returns-on-peer-death~4`.
-- W = 2. The initial check, two re-entries and the switching check consume four passes.
private def waitStart : WaitLoop := { deadline := 10, wakeLimit := 2 }
private def switching : List WaitEvent :=
  [.check 1 false, .wake 2 false, .wake 3 false, .wake 4 false]
private def waitFlood : List WaitEvent :=
  switching ++ [.signal, .signal, .signal, .timerResume 11 false]
private def waitRes := runWait waitStart waitFlood
#guard admittedWaitTrace waitStart waitFlood && passRechecks waitStart waitFlood == 5 &&
  waitRes.passes == 5 && waitRes.stage == .done .expired
private def waitPeer := switching ++ [.signal, .peerDeath 6]
#guard admittedWaitTrace waitStart waitPeer &&
  (runWait waitStart waitPeer).passes == 4 &&
  (runWait waitStart waitPeer).stage == .done .peerDead
private def waitAtD := runWait waitStart [.check 10 false, .check 10 true]
#guard waitAtD.stage == .done .ready && waitAtD.finalizationSteps == 1

-- Filtered signals consume no pass. A wake is an actual recheck.
private def switched := runWait waitStart switching
#guard switched.stage == .timeOnly && admittedWaitStep switched .signal &&
  stepWait switched .signal == switched && !admittedWaitStep switched (.wake 9 false)
#guard [WaitEvent.wake 10 false, .check 10 false, .timerResume 10 false].all fun e =>
  let atD := stepWait switched e
  admittedWaitStep switched e && atD.passes == 5 && atD.stage == .atDeadline &&
    !admittedWaitStep atD (.check 10 false) &&
    (stepWait atD (.sendFail 10)).stage == .done .sendFailed
#guard [WaitEvent.wake 11 false, .check 11 false, .timerResume 11 false].all fun e =>
  let lateStep := stepWait switched e
  admittedWaitStep switched e && lateStep.passes == 5 && lateStep.stage == .done .expired

-- A rollback on this monotonic clock expires a pending wait before a ready result.
-- A wall adjustment is permitted. An earlier commitment survives a subsequent rollback.
#guard (stepWait switched (.wake 3 true)).stage == .done .expired
#guard (stepWait { switched with clock.kind := .wall } (.wake 3 true)).stage == .done .ready
#guard (stepWait waitAtD (.check 9 false)).stage == .done .ready
#guard switched.clock.adopt 1 9 == switched.clock

-- Fifty interruptions leave the time-only resumption available. Readiness at 9 suffices.
private def waitIntr : List WaitEvent :=
  switching ++ (List.range 50).map (fun i => WaitEvent.timerInterrupt (5 + i % 4)) ++
    [.wake 9 true]
#guard admittedWaitTrace waitStart waitIntr && passRechecks waitStart waitIntr == 5 &&
  (runWait waitStart waitIntr).passes == 5 && (runWait waitStart waitIntr).stage == .done .ready
#guard (runWait { deadline := 10, wakeLimit := 0 }
  [.check 0 false, .wake 1 false, .wake 9 true]).stage == .done .ready
#guard (runWait { deadline := 10, wakeLimit := 0 }
  [.check 0 false, .wake 1 false, .wake 11 true]).stage == .done .expired

-- `req~ssr-wait-time-only-unsupported-refused~3`. Remove each capability on its own.
#guard (admitWait
  { wakeLimit := 2, absorbsInterruptions := false, boundedFinalization := true } 10).isNone
#guard (admitWait
  { wakeLimit := 2, absorbsInterruptions := true, boundedFinalization := false } 10).isNone
#guard (admitWait { wakeLimit := 2, absorbsInterruptions := true } 10).isNone
#guard (admitWait { wakeLimit := 2, absorbsInterruptions := true, boundedFinalization := true }
  10) == some waitStart

-- Tier-1B regression (E05-01/02): guarantee admission is order-independent when conflicting
-- declarations appear in either order, and rejects incomplete scope declarations.
private def badAcquireDecl : GuaranteeDecl := { acquireDecl with state := .failed }
#guard (reportFor { setup with guarantees := [acquireDecl, badAcquireDecl] }).guarantees.map
    GuaranteeRow.admitted == [false, false, false, false] &&
  (reportFor { setup with guarantees := [badAcquireDecl, acquireDecl] }).guarantees.map
    GuaranteeRow.admitted == [false, false, false, false] &&
  (reportFor { setup with guarantees := [{ acquireDecl with covered := none }] }).guarantees.map
    GuaranteeRow.admitted == [false, false, false, false]

-- On successful clock reads, early false timer returns cost no pass or premature expiry.
private def waitEarlyResume : WaitLoop :=
  runWait { deadline := 10, wakeLimit := 1 }
    [ .check 1 false, .wake 2 false, .wake 3 false,
      .timerResume 5 false, .timerResume 8 false, .timerResume 10 true ]
#guard waitEarlyResume.passes == 4 && waitEarlyResume.stage == .done .ready

-- Tier-1B regression (E05-13): E2E admission trace short-circuits at `[.preflight, .ttl]` on an
-- expired push offer (never entering `.protection`), while a timely arrival enters all three.
#guard pushCheckTrace channel good (some 15) == (none, [.preflight, .ttl, .protection]) &&
  pushCheckTrace channel good (some 16) == (some .expired, [.preflight, .ttl])

-- Tier-1B regression (E05-17): independent configured authorities are enforced on empty-authority
-- sources; unconfiguring the receiver authority triggers `.authorityMismatch` separately from
-- `.localityConflict`.
#guard !(channelReady { localPublisher with receiverConfigured := .unconfigured }) &&
  match checkChannel { localPublisher with receiverConfigured := .unconfigured } with
  | .error (.receivingPlanRefused iss) => iss.problem == .authorityMismatch
  | _ => false

#guard modes.all fun m =>
  let p := { pkg with image.locked := m == .locked }
  let s := { setup with mode := m }
  let bad := { p with route.endingSources := ⟨some none, none⟩ }
  let t := { s with routes := [bad.route] }
  (install platform p p s 1).isSome && (installChecked platform p p s 1).isOk &&
    (prepare t).builds.map RouteResult.error == [some (.endingPath 12 19)] &&
    (install platform bad bad t 1).isNone && !(installChecked platform bad bad t 1).isOk &&
    (reportFor t).endingPaths == [(12, .absent .undeclared)]
#guard [Mode.report, .enforce, .locked].all fun m =>
  let r := reportFor { setup with mode := m, routes := [route, second] }
  r.findings.length == 1 && r.findings.all fun f =>
    f.rule == budgetRule m && f.requirements.all (fun sid => r.items.any (·.sid == sid)) &&
      r.checks.any (fun row => row.outcome == .failed && row.findings.contains f)
#guard
  let g := { acquireDecl with kind := none, covered := none }
  let row := guaranteeRow { setup with guarantees := [g] } (.route 12) .acquire
  !row.established && row.fields.kind == .missing && row.fields.covered == .missing &&
    row.fields.closure == .verbatim [1]
#guard
  let peer := { neitherRoute with key := 21 }
  let s := { setup with mode := .report, routes := [peer, neitherRoute] }
  let swapped := { s with routes := s.routes.reverse }
  (prepare s).errors.isEmpty && (allFindings s).map Finding.keys == [[19, 21]] &&
    (allFindings s).map Finding.rule == ["req~ssr-qos-neither-asil-reported~2"] &&
    allFindings s == allFindings swapped
#guard
  let e := { setup.evidence with asil := false }
  (buildRoute .enforce neitherRoute e).findings.map Finding.keys == [[19]] &&
    (buildRoute .enforce neitherRoute { setup.evidence with level := none }).findings.isEmpty
#guard modes.all fun m =>
  let detector := { route with key := 21, detector := true }
  let s := { setup with mode := m, routes := [detector, neitherRoute] }
  (prepare s).errors == [(.route 12, .detectorDeadline [] [19])] &&
    (allFindings s).isEmpty


-- `RTFIX-B` (`CL-4A` part 3): on the locked package image, the governed `installChecked` reports a
-- deployment-selected `Enforce` only as `.notQualified`; the image-bound wrapper names the
-- strict-lock refusal, rejects lock drift, and still installs the image's own `Locked` setup.
#guard
  let drift := { setup with mode := .enforce }
  pkg.image.locked && !setup.locked &&
  (match installChecked platform pkg pkg drift 1 with
   | .error .notQualified => true
   | _ => false) &&
  (match installImageBound platform pkg pkg drift 1 with
   | .error (.setupRefused errs) => errs.head? == some (.setup, .policy strictLockFinding)
   | _ => false) &&
  qualified pkg setup && !qualifiedLocked pkg setup &&
  qualifiedLocked pkg { setup with locked := true } &&
  ((installImageBound platform pkg pkg setup 1).toOption.any fun r => r.instanceId == 1)

-- `RTFIX-B` (`RT-12`, `CL-4A` part 2): the setup helper keeps an image lock, the image-bound
-- constructor takes the lock from the image, and a mixed-lock group runs nobody.
#guard
  let relaxed := (setup.withSelection .locked).withSelection .off
  relaxed.locked && !(prepare relaxed).errors.isEmpty &&
  (setup.forImage image .locked).locked == image.locked &&
  (prepare (setup.forImage image .locked)).errors.isEmpty &&
  (enterGroupLocked ⟨.locked, [⟨1, 1, 1, setup⟩, ⟨2, 1, 1, { setup with locked := true }⟩], [],
    16384, setup.repository, setup.statuses⟩).outcomes.isEmpty

-- `RTFIX-B` (`CL-4B`, `CL-4C`, `CL-4D`): whitespace evidence keeps the finding, duplicate and
-- unlawful dispositions never double-destroy or retain non-startup storage.
private def rtfixFailing : Setup :=
  { setup with
    check := { setup.check with passed := false }
    ownedResources := [⟨7, .destroyed, true, false⟩, ⟨7, .destroyed, true, false⟩,
      ⟨8, .retained, true, false⟩] }

#guard
  let ws := { setup with customPlatform := true, customEvidence := some " \t\n" }
  customPlatformFindings ws == [customPlatformFinding] && !(prepare ws).errors.isEmpty &&
  (prepare rtfixFailing).dispositions == [⟨7, .destroyed, true, false, false⟩] &&
  unaccountedOwned rtfixFailing.ownedResources (prepare rtfixFailing).dispositions ==
    [⟨8, .retained, true, false⟩]

end Examples

/-! ## Element configurations (moved from the Safety Spec root, S10)

`req~ssr-element-configurations~3`: a configuration with no supported composition package is
not a supported configuration; the examples check the package and compatibility
evidence used by this model. Removing the package from the sources and removing the last
package citation exercise different checks. -/

namespace ElementConfigurations

/-- An assured route on composition package 7 revision 2 and part 8 revision 3. -/
private def assured : Route :=
  { routeId := 1, key := 1, requested := ⟨1, .cs4, true, 0, false, none, true⟩,
    offered := ⟨1, .cs4, true, 0, false, none, true⟩, finite := none, responseBound := none,
    assurance := some .asilB, assessed := some .asilB, budget := none,
    sources := [.package 7 2, .part 8 3], fact := none, contexts := [1],
    endingSources := ⟨some (some (.declared 1)), none⟩, endingContext := some (1, .eligible),
    assuranceSupport := { configuration := .given (.package 7 2),
                          record := .given (.package 7 2, .established) } }

/-- The same route sourced only from the part. -/
private def partOnly : Route := { assured with sources := [.part 8 3] }

/-- The releaser's revision-bound compatibility statement. -/
private def statement : CompatRecord :=
  { package := .package 7 2, releaser := .supported, components := [.part 8 3], contexts := [1] }

private def offered : Evidence :=
  { packages := [{ id := 7, revision := 2, authority := some .supported }],
    members := some assured.sources, graph := some assured.sources, declared := assured.sources,
    level := some .b, asil := true,
    certificates := [⟨1, .assurance .asilB, assured.assuranceSupport, [1]⟩],
    compatibility := [.package 7 2], compatRecords := [statement] }

#guard [Mode.off, .report, .enforce, .locked].all fun m =>
  (buildRoute m assured offered).error.isNone &&
    (buildRoute m partOnly offered).error ==
      some (.unestablished .assurance (.stale (.package 7 2)))

#guard (packageTriggers assured {}).map (·.rule) = ["req~ssr-strict-rule-package-unoffered~1"]
#guard packageTriggers assured offered = []
#guard packageTriggers partOnly offered = []
#guard (inventoryTriggers partOnly offered).map (·.rule) =
  ["req~ssr-strict-known-failure-scope-no-unproved-exclusion~1"]
#guard (packageTriggers { partOnly with assuranceSupport := {} } offered).map (·.rule) =
  ["req~ssr-strict-rule-package-unoffered~1"]

-- Remove the last configuration citation while retaining an established part record.
-- The missing configuration blocks the mandatory claim even in Off and Report.
private def uncited : Route :=
  { partOnly with assuranceSupport := { record := .given (.part 8 3, .established) } }
#guard [Mode.off, .report, .enforce, .locked].all fun m =>
  let out := buildRoute m uncited offered
  let rule := "req~ssr-strict-rule-package-unoffered~1"
  out.error == some (.unestablished .assurance .configuration) &&
    out.findings.map (·.rule) == (if m == .off then [] else [rule]) &&
    out.findings.all fun f =>
      f.severity == .forbidden && dispatch m f ==
        (if m == .report then none else some (.route 1))

end ElementConfigurations

/-! ## `HAMMER-FIX-B` replay of the Hammer-3/Hammer-2 exploit traces against the hardened paths

Fixtures are copied verbatim from `Hammer3DistributedProbes.H3_01`. Every trace is driven by
`stepTimely`, which equals the governed `step` on every offer, take, service and observation
(`stepTimely_eq_step`). -/
namespace HammerFixB

/-- Pull receiver timing configuration (`latency = 24`, `deadline = 1024`). -/
def timing : Timing :=
  { clock := ⟨1, 65535⟩, binding := .pull true, deadline := 1024, latency := 24,
    resolution := 2, publication := some 10 }

/-- Fitted reaction budget for the pull receiver. -/
def budget : Budget :=
  { period := 980, jitter := 20, readDelay := 20, reaction := 30,
    routeLimit := 1134, ftti := 1134 }

/-- Dedicated single-slot pull QoS. -/
def qos : QoS :=
  { depth := 1, priority := .cs4, reliable := true, dropOldest := false, timing := some timing }

/-- Declared component inventory for setup qualification. -/
def parts : List Source := [.package 7 2, .part 8 3]

/-- Qualified ASIL-B route fixture matching `UPProtocol.Safety.Examples`. -/
def route : Route :=
  { routeId := 12, key := 19, requested := qos, offered := qos, finite := some (.response 182),
    responseBound := some 182, assurance := some .asilB, assessed := some .asilB,
    budget := some budget.routeLimit, sources := parts, fact := none, contexts := [6],
    timingSupport := { phases := .given [1], reset := .given (.scope 3),
                       faults := .given [5, 7], configuration := .given (.package 7 2),
                       record := .given (.part 8 3, .established) },
    endingSources := ⟨some (some (.declared 1)), none⟩, endingContext := some (1, .eligible),
    assuranceSupport := { configuration := .given (.package 7 2),
                          record := .given (.package 7 2, .established) } }

/-- Setup record qualifying `route`. -/
def setup : Setup :=
  { mode := .locked, routes := [route],
    evidence := { declared := parts, graph := some parts, members := some parts, asil := true,
                  level := some .b,
                  certificates := [⟨12, .timing (.response 182), route.timingSupport, [6]⟩,
                    ⟨12, .timing (.detection 1084), route.timingSupport, [6]⟩,
                    ⟨12, .assurance .asilB, route.assuranceSupport, [6]⟩],
                  packages := [{ id := 7, revision := 2, authority := some .supported }],
                  compatibility := [.package 7 2],
                  compatRecords := [{ package := .package 7 2, releaser := .supported,
                                      components := [.part 8 3], contexts := [6] }] },
    capacity := 4096, provider := 4, contract := .package 7 2,
    reachability := [⟨.route 12, .acquire, 77, [1], [1]⟩],
    operations := [⟨.package 7 2, .supported, .part 8 3, .route 12, .acquire, 77, 1⟩],
    utcNs := some 0, releaseDay := 0, check := ⟨4, .package 7 2, true⟩, placed := true }

/-- Qualified component inventory. -/
def inventory : Inventory :=
  { baseline := [⟨1, 9⟩], compiled := [⟨1, 9⟩], released := [⟨1, 9⟩],
    buildReviews := [], releaseReviews := [] }

/-- Locked release image matching `setup`. -/
def image : Image :=
  { revision := 14, element := inventory, wire := inventory, binding := inventory,
    linked := parts, locked := true, embedded := true, abort := true, overflowChecks := true,
    testConfigured := false, testLinked := false }

/-- Dependency path helper. -/
def depPath (op : Operation) (i : Nat) : Path :=
  { operation := op, worker := i, dispatch := i + 1, wake := i + 2,
    callback := i + 3, atomic := i + 4, waitsFor := none }

/-- Valid dependency graph covering two owner slots (`index := 0` and `index := 1`). -/
def graph : Graph :=
  { edges := [(54, 75), (75, 76)], named := [76],
    paths := [depPath .traffic 10, depPath .arrival 20, depPath .deadline 30, depPath .health 40,
      depPath .send 100, depPath .drop 110, depPath .handoff 120, depPath .expiry 130,
      depPath .peerFailure 140, depPath .capacity 150,
      { depPath (.release .element) 50 with waitsFor := some 76 },
      depPath (.release .binding) 60,
      { depPath (.release .element) 80 with index := 1 },
      { depPath (.release .binding) 90 with index := 1 }] }

/-- Memory isolation record. -/
def memory : Access :=
  { transport := 1, level := some .b, writer := some .qm, readerRegion := 21,
    peerRegion := 22, immutable := true, protectedCopy := true, serviceWriters := [8] }

/-- Declared publisher UUri. -/
def publisher : UPProtocol.Basics.UUri :=
  { authorityName := "publisher.example", typeId := 0x1234, instanceId := 1,
    major := 1, resourceId := 0x8001 }

/-- Local format assignment. -/
def formats : Formats := ⟨0xf001, 0xf002, 0xf003, [0xf004], true⟩

/-- Protected topic channel. -/
def channel : Channel :=
  { source := publisher, resource := 0x8001, locality := .explicitNone, peer := .explicitNone,
    dataId := 0x75B13AE9, maxInner := 8, formats, increasing := true, limit := 2 }

/-- Qualified pull receiver package. -/
def pkg : Package :=
  { id := 7, revision := 2, provider := 4, epoch := 42, writer := 8, context := 6, image,
    records := setup.evidence, channel, route, timing, budget, slots := 2, graph, memory,
    costs := { dispatch := 4, fixed := 6, slot := 2, perByte := 1 } }

/-- Platform boundaries admitting serials `≥ 1`. -/
def platform : Boundaries :=
  { fresh := fun region n => decide (region = 21 ∧ n ≥ 1),
    transport := fun ctx a => decide (ctx = 6 ∧ a = memory),
    placed := fun region n size => decide (region = 21 ∧ n = 2 ∧ size = 40),
    execution := fun ctx c => decide (ctx = 6 ∧ c = pkg.costs) }

/-- Minimal raw envelope accepted at pull enqueue boundary (within `32 + maxInner`). -/
def rawEnvelope : Envelope :=
  { attributes := { kind := .publish, source := some publisher },
    metadataBytes := 0, payload := none }

/-- The installed receiver at serial `1`. -/
def rx0 : Receiver pkg := { instanceId := 1 }

#guard (install platform pkg pkg setup 1).isSome

/-- Pull offer at `actual = 10` (occurrence `0`). -/
def rxAfterOffer : Receiver pkg :=
  (stepTimely pkg rx0 (.offer pkg.writer rawEnvelope none ⟨10, 1, 0⟩)).next

/-- Prong A: a service tick at `30` runs before occurrence `0` is reported. -/
def rxAfterService30 : Receiver pkg :=
  (stepTimely pkg rxAfterOffer (.observe (.service 30))).next

/-- Strictly timely report of occurrence `0` (`recorded = 20 ≤ 10 + 24`). -/
def timelyReport20 : QueueReport :=
  { actual := 10, recorded := 20, instanceId := 1, occurrence := 0 }

/-- Prong B: the completed take at `35` drains the queue and frees every owner cell. -/
def rxB : Receiver pkg :=
  (stepTimely pkg rxAfterOffer (.received 0 35 none false)).next

/-- Prong C: a second offer at `35` (dropped as newest) advances the queue boundary to `35`. -/
def rxC : Receiver pkg :=
  (stepTimely pkg rxAfterOffer (.offer pkg.writer rawEnvelope none ⟨35, 1, 1⟩)).next

private theorem rx_facts :
    rxB.instanceId = 1 ∧ rxB.binding.acquired = 1 ∧ rxB.pendingReport 0 = some 10 ∧
    rxB.monitor.origin = 0 ∧ rxB.monitor.now = 35 ∧ rxB.monitor.serial = 0 ∧
    rxB.binding.queued = none ∧
    (List.range pkg.slots).all (fun i => (rxB.cells i).stage == .free) = true ∧
    rxC.instanceId = 1 ∧ rxC.binding.acquired = 2 ∧ rxC.pendingReport 0 = some 10 ∧
    rxC.monitor.origin = 0 ∧ rxC.lastBoundary = 35 := by
  decide +kernel

/-- **`H3-01` prong A blocked:** after the interleaved service tick the timely report is
accepted, spends its credit and advances the gap serial to the acquisition count. -/
theorem h3_01_prongA_blocked :
    let out := stepTimely pkg rxAfterService30 (.report timelyReport20)
    out.refusal = none ∧ out.next.monitor.serial = 1 ∧ out.next.binding.acquired = 1 ∧
    out.next.pendingReport 0 = none ∧ out.next.monitor.now = 30 ∧
    out.next.monitor.origin = 20 := by
  decide +kernel

/-- Every stamp-valid report of occurrence `0` on this installation is accepted on `s`. -/
private theorem occ0_accepted (s : Receiver pkg) (inst : s.instanceId = 1)
    (acq : 0 < s.binding.acquired) (pend : s.pendingReport 0 = some 10)
    (origin : s.monitor.origin = 0) (a : QueueReport) (hi : a.instanceId = 1)
    (ho : a.occurrence = 0) (ha : a.actual = 10) (stamp : a.actual ≤ a.recorded) :
    reportAccepted pkg s a = true := by
  refine (reportAccepted_iff pkg s a).2 ⟨?_, stamp, .inl (by omega)⟩
  have pull : pkg.timing.binding = .pull true := rfl
  simp [freshCredit, pull, inst, hi, ho, ha, acq, pend]

/-- **`H3-01` prong B blocked (universal):** on the drained state every stamp-valid report of
occurrence `0`, timely or late, is accepted, and after it same-backing reinstallation is exactly
a fresh installation at serial `2` (which succeeds, by the evaluated guard below). -/
theorem h3_01_prongB_blocked :
    (∀ a : QueueReport, a.instanceId = 1 → a.occurrence = 0 → a.actual = 10 →
      a.actual ≤ a.recorded → reportAccepted pkg rxB a = true) ∧
    reinstall platform pkg pkg setup (stepTimely pkg rxB (.report timelyReport20)).next =
      install platform pkg pkg setup 2 := by
  obtain ⟨i, acq, pend, orig, _, ser, q, free, _⟩ := rx_facts
  refine ⟨fun a hi ho ha hs => occ0_accepted rxB i (by omega) pend orig a hi ho ha hs, ?_⟩
  · have ok := occ0_accepted rxB i (by omega) pend orig timelyReport20 rfl rfl rfl (by decide)
    have r := (stepTimely_report_reinstall platform pkg pkg setup rxB timelyReport20 ok q free
      (by omega)).1
    rw [r, i]

-- The fresh installation at serial `2` succeeds, so the drained receiver is no longer deadlocked;
-- the governed `step` path still refuses the same report (the OQ-84 boundary).
#guard (install platform pkg pkg setup 2).isSome &&
  (reinstall platform pkg pkg setup (stepTimely pkg rxB (.report timelyReport20)).next).isSome &&
  (step pkg rxB (.report timelyReport20)).refusal == some .arrivalReport

/-- **`H3-01` prong C blocked (universal):** the later queue boundary at `35` no longer blocks
any stamp-valid report of occurrence `0`; both credits are then spent in emission order and the
gap serial reaches the acquisition count. -/
theorem h3_01_prongC_blocked :
    (∀ a : QueueReport, a.instanceId = 1 → a.occurrence = 0 → a.actual = 10 →
      a.actual ≤ a.recorded → reportAccepted pkg rxC a = true) ∧
    (let r0 := (stepTimely pkg rxC (.report timelyReport20)).next
     let r1 := (stepTimely pkg r0 (.report ⟨⟨35, 36⟩, 1, 1⟩)).next
     r1.monitor.serial = 2 ∧ r1.binding.acquired = 2 ∧ r1.pendingReport 0 = none ∧
       r1.pendingReport 1 = none) := by
  obtain ⟨_, _, _, _, _, _, _, _, i, acq, pend, orig, _⟩ := rx_facts
  exact ⟨fun a hi ho ha hs => occ0_accepted rxC i (by omega) pend orig a hi ho ha hs,
    by decide +kernel⟩

/-- Emission order is still enforced: a report stamped before the last recorded emission is
refused as `.arrivalReport` and spends nothing. -/
theorem h3_01_emission_order_kept :
    let r0 := (stepTimely pkg rxC (.report timelyReport20)).next
    let late := stepTimely pkg r0 (.report ⟨⟨35, 19⟩, 1, 1⟩)
    late.refusal = some .arrivalReport ∧ late.next.pendingReport 1 = some 35 ∧
      late.next.monitor = r0.monitor := by
  decide +kernel

-- `H2-11b` blocked: blank adoption words are reported as Draft; recorded words are kept; a
-- malformed identifier is refused by name instead of being given revision `0`. Malformed
-- identifiers are assembled from pieces so that no source literal looks like a cited item.
private def adoptionSid : String := "req~ssr-strict-report-status-words-adoption~1"
#guard (statusAtReported "repo@1" [⟨"repo@1", adoptionSid, 1, some ""⟩]
  adoptionSid).adoption == some "Draft"
#guard (statusAtReported "repo@1" [⟨"repo@1", adoptionSid, 1, some "   "⟩]
  adoptionSid).adoption == some "Draft"
#guard (statusAtReported "repo@1" [⟨"repo@1", adoptionSid, 1, some "Adopted"⟩]
  adoptionSid).adoption == some "Adopted"
#guard match statusAtChecked "repo@1" [] "malformed-sid-no-rev" with
  | .error (.malformedSid sid) => sid == "malformed-sid-no-rev"
  | .ok _ => false
#guard
  let t := "~"
  let k := "req"
  sidRevision? adoptionSid == some 1 &&
    [k ++ t ++ "x" ++ t ++ "0", k ++ t ++ t ++ "1", k ++ t ++ "a" ++ t ++ "b" ++ t ++ "1",
      " " ++ t ++ "x" ++ t ++ "1", k ++ t ++ "x" ++ t, "malformed-sid-no-rev"].all
      (sidRevision? · == none)
-- Every item the canonical example report cites has a strict identifier and that revision.
#guard (reportFor Examples.setup).items.all fun row =>
  sidRevision? row.sid == some row.revision &&
    (statusAtChecked Examples.setup.repository Examples.setup.statuses row.sid).toOption.any
      (· == row)

end HammerFixB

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
