-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Thm.Safety.Startup

/-!
# Executable ground tests and concrete regressions for `UPProtocol.Thm.Safety.Startup`

Relocated from `UPProtocol.Thm.Safety.Startup` so `UPProtocol/Thm/` holds strictly symbolic parameterized theorems.
-/

namespace UPProtocol

namespace Safety

/-- Under the strict-build setting, omitting a deployment selection yields `Locked`
(`req~ssr-strict-default-state-locked~1`). -/
theorem strict_lock_default_selection :
    selectMode true none = some .locked ∧ (Selection.locked).mode = .locked :=
  ⟨rfl, rfl⟩

/-- Rejected restart: a running/stopped pair
with duplicated participant `1` admits no supervisor premise, and with distinct participants and a
recorded history the restarted phases refuse the saved `.enter 0`. -/
private def rt11Ended : List Phase := [.running [], .safeStop []]

private def rt11Witness : SupervisorDomainEnd rt11Ended :=
  { domain := ⟨1, 0, rt11Ended, [⟨1, true⟩, ⟨2, true⟩], [0, 1]⟩
    coversWholeDomain := rfl
    participantsUnique := by decide
    coversParticipants := by decide
    domainEnded := rfl
    historyCoversLive := by intro n hn; simp [rt11Ended] at hn
    historyPerMember := by decide
    nextIncarnation := 1
    freshIncarnation := by decide
    freshToken := 2
    tokenFresh := by intro n hn; simp at hn; omega }

theorem rt11_replay_blocked :
    (¬ ∃ e : SupervisorDomainEnd rt11Ended,
      e.domain = ⟨1, 0, rt11Ended, [⟨1, true⟩, ⟨1, true⟩], [0, 1]⟩) ∧
    restartGroup rt11Ended rt11Witness = [.init 2, .init 2] ∧
    ∀ p ∈ restartGroup rt11Ended rt11Witness, ∀ s : Setup,
      advance p (.enter 0 s) = (p, some (advanceError none .setup .consumed)) :=
  ⟨restart_blocked_by_duplicate_participants _ _ (by decide), rfl,
    fun p hp s => restart_refuses_prior_tokens _ rt11Witness 0 (by decide) s p hp⟩

/-- The four preflight causes of the wrapped group entry are pairwise distinct: no preflight tag
is discarded or conflated. -/
theorem group_preflight_causes_distinct :
    [Cause.storage, Cause.duplicateKey, Cause.capability,
      Cause.policy strictLockFinding].Nodup := by
  decide

/-- Strict-lock and custom-platform refusals keep their exact finding tags, distinct from each
other and from the capacity refusal. -/
theorem lock_custom_tags_distinct :
    [Cause.policy strictLockFinding, Cause.policy customPlatformFinding, Cause.storage].Nodup := by
  decide

namespace Regression

/-- Fixture timing with a finite detection bound. -/
private def timing : Timing :=
  { clock := ⟨1, 65535⟩, binding := .pull true, deadline := 1024, latency := 24,
    resolution := 2, publication := some 10 }

/-- Fixture functional settings. -/
private def qos : QoS :=
  { depth := 1, priority := .cs4, reliable := true, dropOldest := false, timing := some timing }

/-- Fixture part and package revisions. -/
private def parts : List Source := [.package 7 2, .part 8 3]

/-- An assured route with established timing and assurance support. -/
private def route : Route :=
  { routeId := 12, key := 19, requested := qos, offered := qos, finite := some (.response 182),
    endingSources := ⟨some (some (.declared 1)), none⟩, endingContext := some (1, .eligible),
    responseBound := some 182, assurance := some .asilB, assessed := some .asilB,
    budget := some 1134, sources := parts, fact := none, contexts := [6],
    timingSupport := { phases := .given [1], reset := .given (.scope 3),
                       faults := .given [5, 7], configuration := .given (.package 7 2),
                       record := .given (.part 8 3, .established) },
    assuranceSupport := { configuration := .given (.package 7 2),
                          record := .given (.package 7 2, .established) } }

/-- A revision-bound compatibility statement from the supplier. -/
private def compat : CompatRecord :=
  { package := .package 7 2, releaser := .supported, components := [.part 8 3], contexts := [6] }

/-- Fixture evidence that passes every Locked check. -/
private def evidence : Evidence :=
  { declared := parts, graph := some parts, members := some parts, asil := true,
    packages := [{ id := 7, revision := 2, authority := some .supported }],
    level := some .b, compatibility := [.package 7 2], compatRecords := [compat],
    certificates := [⟨12, .timing (.response 182), route.timingSupport, [6, 7]⟩,
      ⟨12, .assurance .asilB, route.assuranceSupport, [6, 7]⟩] }

/-- A Locked setup that enters runtime mode. -/
private def setup : Setup :=
  { mode := .locked, routes := [route], evidence, capacity := 4096, provider := 4,
    reachability := [⟨.route 12, .release, 77, [1], [1, 2]⟩],
    operations := [1, 2].map (fun op =>
      ⟨.package 7 2, .supported, .part 8 3, .route 12, .release, 77, op⟩),
    contract := .package 7 2, utcNs := some 0, releaseDay := 0, check := ⟨4, .package 7 2, true⟩,
    placed := true }

/-- Every strict-mode state. -/
private def modes : List Mode := [.off, .report, .enforce, .locked]

/-- Setup enters runtime mode. -/
private def enters (s : Setup) : Bool := (prepare s).errors.isEmpty

#guard enters setup

#guard modes.all fun m => enters { setup with mode := m }

/-- An active deviation on part 8 revision 3. -/
private def deviation : Issue :=
  { source := .part 8 3, id := 42, revision := 2, qualifier := some 5, failure := false }

/-- A valid current acknowledgement of `deviation`. -/
private def ack : Ack :=
  { source := .part 8 3, id := 42, revision := 2, reference := "review-12",
    approver := "reviewer", date := "2026-12-12" }

/-- Evidence with the deviation and the given acknowledgements. -/
private def withAcks (acks : List Ack) : Evidence := { evidence with issues := [deviation], acks }

/-- A Locked setup with the given acknowledgements. -/
private def acked (acks : List Ack) : Setup := { setup with evidence := withAcks acks }

/-- The audit's missing-identifier record. -/
private def missingId : Ack := { ack with suppliedIds := some [] }

#guard enters (acked [ack]) && enters (acked [{ ack with revision := 1 }, ack])

#guard !enters (acked [])

#guard !enters (acked [{ ack with revision := 1 }])

-- A missing identifier neither discharges the deviation nor invents reach.
#guard current deviation missingId = false

#guard (ackRows [route] (withAcks [missingId])).map (fun a => (a.valid, a.routes, a.unresolved)) =
  [(false, [], true)]

#guard (deviationRows [route] (withAcks [missingId])).map (·.2.1) = [false]

#guard !enters (acked [missingId])

-- Bundled and unknown supplied identifiers are rejected.
#guard !enters (acked [{ ack with suppliedIds := some [(none, 42), (none, 9)] }])

#guard !enters (acked [{ ack with suppliedIds := some [(none, 9)] }])

-- A missing revision is unmatched, invalid and unresolved even if the identifier resolves.
#guard (ackRows [route] (withAcks [{ ack with suppliedRevisions := some [none] }])).map
  (fun a => (a.status, a.valid, a.unresolved)) = [(.unmatched, false, true)]

#guard !enters (acked [{ ack with suppliedRevisions := some [none] }])

-- An unqualified identifier that resolves uniquely is accepted; a source collision is not.
#guard enters (acked [{ ack with suppliedIds := some [(none, 42)] }])

#guard !enters { setup with evidence := { withAcks [{ ack with suppliedIds := some [(none, 42)] }]
  with issues := [deviation, { deviation with source := .package 7 2 }] } }

-- Coverage does not depend on acknowledgement order.
#guard enters (acked [missingId, ack]) && enters (acked [ack, missingId])

/-- A complete route-scoped declaration bound to installed, releaser-bound revisions. -/
private def release : GuaranteeDecl :=
  { scope := .route 12, guarantee := .release, kind := some .routeScoped, message := some 77,
    required := true,
    state := .established, configuration := some (.package 7 2), evidence := some (.part 8 3),
    covered := some [1], closure := some [1, 2], contexts := some [6], phases := some [1],
    domain := some .notApplicable, causes := some .notApplicable }

/-- The setup with the given declarations. -/
private def guarded (ds : List GuaranteeDecl) : Setup := { setup with guarantees := ds }

/-- The release row of route 12. -/
private def releaseRow (s : Setup) : GuaranteeRow := guaranteeRow s (.route 12) .release

/-- The guarantee refusals of a setup. -/
private def gaps (s : Setup) : List (Subject × Cause) := guaranteeErrors s

#guard enters (guarded [release]) && (releaseRow (guarded [release])).admitted

-- A2 inverted: a failed required guarantee is refused by name in every mode.
#guard gaps (guarded [{ release with state := .failed }]) =
  [(.route 12, .guarantee (.route 12) .release .unestablished)]

#guard modes.all fun m => !enters { guarded [{ release with state := .failed }] with mode := m }

-- An established flag with no scope fields and uninstalled part-99 references is refused.
/-- The audit's bare established flag over uninstalled part-99 references. -/
private def bare : GuaranteeDecl :=
  { scope := .route 12, guarantee := .release, kind := some .routeScoped, message := some 77,
    required := true,
    state := .established, configuration := some (.part 99 0), evidence := some (.part 99 0) }

#guard gaps (guarded [bare]) =
  [(.route 12, .guarantee (.route 12) .release .missingField)]

#guard gaps (guarded [{ release with
    configuration := some (.part 99 0), evidence := some (.part 99 0) }]) =
  [(.route 12, .guarantee (.route 12) .release (.component (.part 99 0)))]

-- Blank and omitted domain or cause fields are missing scopes; `not applicable` is not.
#guard gaps (guarded [{ release with causes := none }]) =
  [(.route 12, .guarantee (.route 12) .release .missingField)]

#guard gaps (guarded [{ release with contexts := some [] }]) =
  [(.route 12, .guarantee (.route 12) .release .missingField)]

-- Contradictory declarations are ambiguous and refused in either order.
#guard gaps (guarded [release, { release with state := .failed }]) =
  gaps (guarded [{ release with state := .failed }, release])

#guard gaps (guarded [release, { release with state := .failed }]) =
  [(.route 12, .guarantee (.route 12) .release .ambiguous)]

#guard enters (guarded [release, release])

-- A required scope with no declaration at all is refused as omitted.
#guard gaps { setup with requires := [(.route 12, .release)] } =
  [(.route 12, .guarantee (.route 12) .release .omitted)]

-- Evidence that is a part revision alone is not releaser-bound configuration.
#guard !enters (guarded [{ release with configuration := some (.part 8 3) }])

/-- The `(required, established, admitted)` triple of the release row. -/
private def triple (s : Setup) : Bool × Bool × Bool :=
  let r := releaseRow s
  (r.required, r.established, r.admitted)

#guard triple (guarded [release]) = (true, true, true)

#guard triple { guarded [release] with placed := false } = (true, true, false)

#guard triple (guarded [{ release with required := false }]) = (false, true, false)

#guard triple setup = (false, false, false)

#guard triple (guarded [{ release with state := .unknown }]) = (true, false, false)

/-- A detector endpoint without timing. -/
private def detector (key : Nat) (evt : Bool) : Route :=
  let q := { qos with timing := none, eventOnly := evt }
  { route with key, requested := q, offered := q, finite := none, detector := true }

#guard modes.all fun m => !enters { setup with mode := m, routes := [detector 19 true] }

#guard modes.all fun m => !enters { setup with mode := m, routes := [detector 19 false] }

#guard detectorRefusals [detector 19 true] = [(.route 12, .detectorDeadline [19] [19])]

#guard detectorRefusals [detector 19 false] = [(.route 12, .detectorDeadline [] [19])]

-- Mixed declarations: every offending endpoint is named, whatever the order.
#guard detectorRefusals [detector 30 true, route, detector 21 false] =
  [(.route 12, .detectorDeadline [30] [21, 30])]

#guard detectorRefusals [detector 21 false, detector 30 true, route] =
  detectorRefusals [detector 30 true, route, detector 21 false]

-- A detector route whose endpoints all declare a deadline is not refused.
#guard detectorRefusals [{ route with detector := true }] = []

-- The ASIL neither-declaration finding names its endpoint key.
#guard (inspectRoute .report (detector 19 false |> fun r => { r with detector := false })
  evidence).filterMap (fun f => if f.rule = "req~ssr-qos-neither-asil-reported~2"
    then some f.keys else none) = [[19]]

example : ¬ ReportObligation setup { reportFor setup with provider := setup.provider + 1 } :=
  fun h => by
    have := congrArg Report.provider (report_obligation_unique _ _ h)
    simp [reportFor] at this

example : ¬ ReportObligation setup { reportFor setup with packages := [] } :=
  fun h => by
    have := congrArg Report.packages (report_obligation_unique _ _ h)
    simp [reportFor, setup, evidence] at this

example : ¬ ReportObligation setup { reportFor setup with skipped := [.graphMembership] } :=
  fun h => by
    have := congrArg Report.skipped (report_obligation_unique _ _ h)
    simp [reportFor, expectedSkipped, setup, evidence] at this

example : ¬ ReportObligation setup { reportFor setup with duplicateIssues := true } :=
  fun h => by
    have := congrArg Report.duplicateIssues (report_obligation_unique _ _ h)
    revert this; decide

/-- Setup with the given package rows and compatibility records. -/
private def packaged (rows : List PackageRow) (cs : List CompatRecord) : Setup :=
  { setup with evidence := { evidence with packages := rows, compatRecords := cs } }

#guard !enters (packaged [{ id := 7, revision := 2, authority := some (.extension "") }]
  [{ compat with releaser := .extension "" }])

#guard enters (packaged [{ id := 7, revision := 2, authority := some (.extension "c") }]
  [{ compat with releaser := .extension "c" }])

-- The statement must come from the disclosed releaser.
#guard !enters (packaged [{ id := 7, revision := 2, authority := some (.extension "c") }]
  [compat])

-- A disclosure alone, a self-referential record, an empty one or one missing a part fails.
#guard !enters (packaged evidence.packages [])

#guard !enters (packaged evidence.packages [{ compat with components := [.package 7 2] }])

#guard !enters (packaged evidence.packages [{ compat with contexts := [] }])

#guard !enters (packaged evidence.packages [{ compat with components := [.part 8 2] }])

-- Disclosed residual gaps outside actual use remain disclosures, not refusals; an uncovered
-- actual runnable context (`6`) IS refused.
/-- A supplier package disclosing residual gaps, uncovered contexts outside actual use and
conditions. -/
private def disclosed : PackageRow :=
  { id := 7, revision := 2, authority := some .supported, gaps := [1], uncovered := [99],
    conditions := [42] }

#guard enters (packaged [disclosed] [compat])

#guard !enters (packaged [{ disclosed with uncovered := [6] }] [compat])

-- `req~ssr-strict-report-capacity-preflight~2`: the bound covers guarantee and detector refusals.
#guard rows (reportFor { guarded [release, { release with state := .failed }] with
  routes := [route, detector 30 true] }) ≤
  requiredCapacity { guarded [release, { release with state := .failed }] with
    routes := [route, detector 30 true] }

#guard (prepare { guarded [{ release with state := .failed }] with
  capacity := requiredCapacity (guarded [{ release with state := .failed }]) - 1 }).errors =
  [(.setup, .storage)]

-- `req~ssr-mode-one-way~2`: runtime entry is final; a fresh attempt from runtime is refused.
#guard advance (.running [route]) (.enter 0 setup) =
  (.running [route], some ⟨.transport, .runtime, none, .nonSetter .invalidPhase, []⟩)

#guard advance (.running [route]) .stop = (.safeStop [route], none)

#guard (advance (.safeStop [route]) (.enter 0 setup)).1 = .safeStop [route]

-- `req~ssr-qos-consistent-declarations~2`,
-- `req~ssr-qos-consistent-overflow~2`, `req~ssr-qos-consistent-history~2`
-- Omitted settings resolve to the documented default first.
/-- A documented-defaults profile. -/
private def defaults : SharedDefaults := ⟨true, false, 0⟩

/-- An endpoint of route 12 with the given shared declaration. -/
private def declared (key : Nat) (d : SharedDecl) : Route :=
  let q := d.resolve defaults qos
  { route with key, requested := q, offered := q }

#guard conflicts [declared 1 {}, declared 2 { reliable := some true }] = []

#guard conflicts [declared 1 {}, declared 2 { history := some 0, dropOldest := some false }] = []

#guard conflicts [declared 1 {}, declared 2 { reliable := some false }] = [(12, .reliability)]

#guard conflicts [declared 2 { reliable := some false }, declared 1 {}] = [(12, .reliability)]

#guard conflicts [declared 1 {}, declared 2 { dropOldest := some true }] = [(12, .overflow)]

#guard conflicts [declared 2 { history := some 4 }, declared 1 {}] = [(12, .history)]

-- `req~ssr-detection-bound-finding-names-endpoint~2`: every failing endpoint with D, L, r and
-- its bound, plus the budget, in one finding independent of declaration order.
/-- An endpoint with a deadline too slow for a tight budget. -/
private def slow (key : Nat) : Route := { route with key, budget := some 10 }

#guard budgetFindings .locked [slow 31, slow 20] = budgetFindings .locked [slow 20, slow 31]

#guard (budgetFindings .report [slow 31, slow 20]).map (fun f =>
  (f.subject == .route 12, f.endpoints.map fun b => (b.key, b.deadline, b.latency, b.resolution,
    b.bound), f.budget)) ==
  [(true, [(20, 1024, 24, 2, timing.detection), (31, 1024, 24, 2, timing.detection)], some 10)]

-- `req~ssr-strict-declared-graph-admit-asil-helper~2`: selecting one helper never admits another.
/-- A startup helper in the claimed graph. -/
private def helper (part : Source) (selected : Bool) : UseSite :=
  { part, kind := .helper, role := 1, declaredRole := some 1, permitted := [1], selected,
    accounted := true }

/-- Evidence with one selected and one unselected helper in the claimed graph. -/
private def twoHelpers : Evidence :=
  { evidence with
    graph := some (.part 9 1 :: .part 9 2 :: parts),
    members := some (.part 9 1 :: .part 9 2 :: parts),
    uses := [helper (.part 9 1) true, helper (.part 9 2) false] }

#guard (transition .locked twoHelpers).filterMap (fun f =>
  if f.rule = "req~ssr-strict-declared-graph-finding-unadmitted~1" then f.site.map (·.part)
  else none) = [.part 9 2]

-- `req~ssr-strict-graph-not-by-name~2`: the observed graph decides, by exact revision, and a
-- missing claimed graph is refused on its observed absence.
#guard ((transition .locked
    { evidence with graph := some [.part 9 0], uses := [helper (.part 9 1) true] }).map
      Finding.rule).contains
  "req~ssr-strict-declared-graph-finding-unadmitted~1"

#guard ((transition .locked { evidence with graph := none }).map Finding.rule).contains
  "req~ssr-strict-declared-graph-finding-missing-decl~1"

-- S01: orphan requirements, falsely evidenced orphan helper, declaration-only requirement,
-- duplicate helper yielding 4 rows, named refusal and capacity C-1 vs C.
/-- A falsely evidenced declaration on unconfigured helper 41 using globally declared sources. -/
private def orphanHelperDecl : GuaranteeDecl :=
  { release with scope := .helper 41, kind := some .helperLocal, required := true }

#guard modes.all fun m =>
  !enters { setup with mode := m, requires := [(.helper 9, .release)] }

#guard gaps { setup with requires := [(.helper 9, .release)] } =
  [(.setup, .guarantee (.helper 9) .release .unconfigured)]

#guard modes.all fun m =>
  !enters { setup with mode := m, requires := [(.route 404, .cleanup)] }

#guard gaps { setup with requires := [(.route 404, .cleanup)] } =
  [(.route 404, .guarantee (.route 404) .cleanup .unconfigured)]

#guard modes.all fun m => !enters { guarded [orphanHelperDecl] with mode := m }

#guard gaps (guarded [orphanHelperDecl]) =
  [(.setup, .guarantee (.helper 41) .release .unconfigured)]

#guard ((reportFor { setup with helperScopes := [41, 41] }).guarantees.filter
  (fun row => row.scope == .helper 41)).length = 4

#guard
  let s := { setup with helperScopes := [41, 41],
                        requires := [(.helper 9, .release), (.route 404, .cleanup)] }
  rows (reportFor s) ≤ requiredCapacity s &&
  (prepare { s with capacity := requiredCapacity s - 1 }).errors == [(.setup, .storage)] &&
  (prepare { s with capacity := requiredCapacity s }).written

-- S02: exclusive endpoint deadline choice (with/without detector, both orders, valid mixed
-- choices on ordinary routes, neither-declared policy on ASIL vs QM).
/-- An endpoint declaring both a deadline and `event_only()`. -/
private def bothChoice (key : Nat) (det : Bool) : Route :=
  let q := { qos with eventOnly := true }
  { route with key, requested := q, offered := q, detector := det }

#guard modes.all fun m => !enters { setup with mode := m, routes := [bothChoice 19 false] }

#guard modes.all fun m => !enters { setup with mode := m, routes := [bothChoice 19 true] }

#guard deadlineChoiceRefusals [bothChoice 30 false, bothChoice 19 false] =
  [(.route 12, .deadlineAndEventOnly 12 [.deadline, .eventOnly] [19, 30])]

#guard deadlineChoiceRefusals [bothChoice 19 false, bothChoice 30 false] =
  deadlineChoiceRefusals [bothChoice 30 false, bothChoice 19 false]

#guard detectorRefusals [bothChoice 19 true, detector 21 false] =
  [(.route 12, .detectorDeadline [19] [21])]

#guard detectorRefusals [detector 21 false, bothChoice 19 true] =
  detectorRefusals [bothChoice 19 true, detector 21 false]

/-- Valid explicit `event_only()` endpoint on an ordinary (non-detector) route. -/
private def validEventOnly (key : Nat) : Route :=
  let q := { qos with timing := none, eventOnly := true }
  { route with key, requested := q, offered := q, finite := none, detector := false }

#guard modes.all fun m => enters { setup with mode := m, routes := [route, validEventOnly 20] }

/-- Ordinary non-detector endpoint declaring neither a deadline nor `event_only()`. -/
private def neitherEndpoint : Route :=
  let q := { qos with timing := none, eventOnly := false }
  { route with key := 22, requested := q, offered := q, finite := none, detector := false }

#guard enters { setup with mode := .off, routes := [neitherEndpoint] }

#guard enters { setup with mode := .report, routes := [neitherEndpoint] }

#guard !enters { setup with mode := .enforce, routes := [neitherEndpoint] }

#guard !enters { setup with mode := .locked, routes := [neitherEndpoint] }

#guard modes.all fun m =>
  enters { setup with mode := m, routes := [neitherEndpoint],
                      evidence := { evidence with asil := false, level := none } }

-- S03: part-only assured route, conflicting authority permutations, identical repeats.
/-- Part-only assured route (cites no composition package). -/
private def partOnlyRoute : Route :=
  { route with
    sources := [.part 8 3],
    timingSupport := { route.timingSupport with configuration := .given (.part 8 3) },
    assuranceSupport := { record := .given (.part 8 3, .established) } }

#guard (packageTriggers partOnlyRoute evidence).map Trigger.rule =
  ["req~ssr-strict-rule-package-unoffered~1"]

#guard modes.all fun m => !enters { setup with mode := m, routes := [partOnlyRoute] }

#guard ((reportFor { setup with mode := .report, routes := [partOnlyRoute] }).findings.map
  Finding.rule).contains "req~ssr-strict-rule-package-unoffered~1"

#guard !enters { setup with mode := .enforce, routes := [partOnlyRoute] }

#guard !enters { setup with mode := .locked, routes := [partOnlyRoute] }

/-- Supported, missing and blank authority disclosures for package 7 revision 2. -/
private def pkgSupported : PackageRow := { id := 7, revision := 2, authority := some .supported }

private def pkgMissing : PackageRow := { id := 7, revision := 2, authority := none }

private def pkgBlank : PackageRow := { id := 7, revision := 2, authority := some (.extension "") }

#guard !enters (packaged [pkgSupported, pkgMissing] [compat])

#guard !enters (packaged [pkgMissing, pkgSupported] [compat])

#guard !enters (packaged [pkgSupported, pkgBlank] [compat])

#guard !enters (packaged [pkgBlank, pkgSupported] [compat])

#guard !releaserBound { evidence with packages := [pkgSupported, pkgMissing] } (.package 7 2)

#guard !releaserBound { evidence with packages := [pkgMissing, pkgSupported] } (.package 7 2)

#guard enters (packaged [pkgSupported, pkgSupported] [compat])

-- S04: execution-context coverage on route 12 and configured helper 41.
/-- Setup with configured helper 41 running in the given actual contexts. -/
private def withHelper (actualCtxs : List Nat) (declCtxs : List Nat)
    (compatCtxs : List Nat) : Setup :=
  let hDecl : GuaranteeDecl :=
    { release with scope := .helper 41, kind := some .helperLocal, contexts := some declCtxs }
  { setup with
    helperScopes := [41], helperContexts := [(41, actualCtxs)], guarantees := [hDecl],
    helperParts := [(41, parts)], helperPackages := [(41, .package 7 2)],
    reachability := [⟨.helper 41, .release, 77, [1], [1, 2]⟩],
    operations := setup.operations.map (fun w => { w with scope := .helper 41 }),
    evidence := { evidence with compatRecords := [{ compat with contexts := compatCtxs }] } }

#guard !enters (packaged evidence.packages [{ compat with contexts := [99] }])

#guard !enters (guarded [{ release with contexts := some [99] }])

#guard !enters (guarded [{ release with contexts := some [6, 99] }])

#guard !enters { setup with routes := [{ route with contexts := [6, 7] }] }

#guard enters { setup with
  routes := [{ route with contexts := [6, 7] }],
  guarantees := [{ release with contexts := some [6, 7] }],
  evidence := { evidence with compatRecords := [{ compat with contexts := [6, 7] }] } }

#guard !enters (withHelper [6] [99] [6, 99])

#guard !enters (withHelper [6, 7] [6] [6, 7])

#guard !enters (withHelper [6] [6, 99] [6])

#guard enters (withHelper [6, 7] [6, 7] [6, 7])

#guard !enters { withHelper [6] [6] [6] with
  evidence := { evidence with compatRecords := [{ compat with package := .package 7 3 }] } }

#guard !enters { withHelper [6] [6] [6] with
  evidence := { evidence with compatRecords := [{ compat with releaser := .extension "other" }] } }

-- S05: fieldwise report preserves common fields under both orders, distinguishes ambiguity from
-- omission, preserves mixed presence vs unanimous absence, and refuses ambiguous required.
/-- Two optional release declarations disagreeing only on covered operations `[1]` vs `[9]`. -/
private def optRel1 : GuaranteeDecl := { release with required := false, covered := some [1] }

private def optRel9 : GuaranteeDecl := { release with required := false, covered := some [9] }

/-- Theorem `fieldwise_report_preserves_common`: two optional release records disagreeing only on
operations `[1]` vs `[9]` distinguish ambiguity from omission under both orders, retain closure
`[1, 2]` and contexts `[6]`, preserve explicit `notApplicable`, mark only operations ambiguous,
and refuse when required (`req~ssr-strict-report-rg-transitive-closure~2`). -/
theorem fieldwise_report_preserves_common :
    let r12 := guaranteeRow (guarded [optRel1, optRel9]) (.route 12) .release
    let r21 := guaranteeRow (guarded [optRel9, optRel1]) (.route 12) .release
    let rOm := guaranteeRow setup (.route 12) .release
    r12.fields = r21.fields ∧
    r12.fields ≠ rOm.fields ∧
    r12.fields.covered = .ambiguous ∧
    rOm.fields.covered = .missing ∧
    r12.fields.closure = .verbatim [1, 2] ∧
    r12.fields.contexts = .verbatim [6] ∧
    r12.fields.phases = .verbatim [1] ∧
    r12.fields.domain = .verbatim .notApplicable ∧
    r12.fields.causes = .verbatim .notApplicable ∧
    r12.fields.kind = .verbatim .routeScoped ∧
    gapFor (guarded [{ optRel1 with required := true }, { optRel9 with required := true }])
      (.route 12) .release = some .ambiguous ∧
    gapFor (guarded [{ optRel9 with required := true }, { optRel1 with required := true }])
      (.route 12) .release = some .ambiguous := by
  decide

-- Mixed presence vs unanimous absence: `[some [1], none]` is `ambiguous`, `[none, none]` `missing`.
#guard (guaranteeRow (guarded [{ optRel1 with covered := some [1] },
  { optRel1 with covered := none }]) (.route 12) .release).fields.covered = .ambiguous

#guard (guaranteeRow (guarded [{ optRel1 with covered := none },
  { optRel1 with covered := some [1] }]) (.route 12) .release).fields.covered = .ambiguous

#guard (guaranteeRow (guarded [{ optRel1 with covered := none },
  { optRel1 with covered := none }]) (.route 12) .release).fields.covered = .missing

-- Erasing `fields` on a guarantee row fails `ReportObligation`.
example :
    let s := guarded [optRel1, optRel9]
    let r := reportFor s
    ¬ ReportObligation s
      { r with guarantees := r.guarantees.map fun row => { row with fields := {} } } := by
  intro s r h
  have eq := congrArg Report.guarantees (report_obligation_unique s _ h)
  revert eq
  decide

-- S06: acknowledgement history keyed by exact deviation (active 4, history [3]).
/-- Active deviation at revision 4 with superseded history `[3]`. -/
private def dev4 : Issue :=
  { source := .part 8 3, id := 42, revision := 4, qualifier := none, failure := false,
    superseded := [3] }

/-- Foreign deviation on another source carrying `[1]` in its own history. -/
private def foreignDev : Issue :=
  { source := .package 7 2, id := 99, revision := 4, qualifier := none, failure := false,
    superseded := [1] }

/-- Evidence containing both `dev4` and `foreignDev`. -/
private def histEv : Evidence := { evidence with issues := [dev4, foreignDev] }

/-- Acknowledgement for `dev4` at revision `rev`. -/
private def ackRev (rev : Nat) : Ack := { ack with revision := rev }

#guard ackStatus histEv (ackRev 4) = .current

#guard ackStatus histEv (ackRev 3) = .stale

#guard ackStatus histEv (ackRev 1) = .unmatched

#guard ackStatus histEv (ackRev 5) = .unmatched

-- Invalid provenance preserves revision status (`current`/`stale`) while failing validity.
#guard ackStatus histEv { ackRev 4 with approver := "" } = .current

#guard ackValid histEv { ackRev 4 with approver := "" } = false

#guard covers histEv dev4 { ackRev 4 with approver := "" } = false

#guard covers histEv dev4 (ackRev 3) = false

#guard covers histEv dev4 (ackRev 1) = false

#guard covers histEv dev4 (ackRev 5) = false

private def groupCall (mode : Mode) (partialRun : Bool) : GroupCall :=
  let a := { setup with mode }
  let b := if partialRun then { a with utcNs := none } else a
  ⟨mode, [⟨1, 0, 0, a⟩, ⟨2, 1, 1, b⟩, ⟨3, 2, 2, a⟩], [4, 5], 4096, setup.repository, []⟩

#guard
  let g := groupCall .locked true
  let c := requiredGroupCapacity g
  let out := enterGroup { g with capacity := c }
  enterGroup { g with capacity := c - 1 } == ⟨[], false, some .storage, none⟩ &&
  !out.success && out.outcomes.map GroupOutcome.phase == [.running [route], .init 2, .init 2] &&
  out.outcomes.map GroupOutcome.attempted == [true, true, false] &&
  out.outcomes.map GroupOutcome.errors == [[], [(.transport, .clocks 4 .nonSetter)], []] &&
  out.report.any fun r => groupRows r ≤ c && r.finalCheck == .failed &&
    r.findings.map Prod.fst == [2, 3, 4, 5] && r.refusals.map Prod.fst == [2, 3, 4, 5]

#guard
  let c := requiredCapacity setup
  let g : GroupCall := ⟨.locked, [⟨c + 2, 0, 0, setup⟩], List.range (c + 1),
    c, setup.repository, []⟩
  (enterGroup g).preflight == some .storage

#guard
  let g := groupCall .report false
  let out := enterGroup g
  out.success && out.report.any fun r =>
    r.findings.map Prod.fst == [4, 5] && r.refusals.isEmpty && r.finalCheck == .failed

#guard !(enterGroup (groupCall .enforce false)).success

#guard (enterGroup { groupCall .locked false with omitted := [] }).report.any fun r =>
  r.finalCheck == .passed && r.findings.isEmpty

#guard
  let out := enterGroup { groupCall .off false with capacity := 0 }
  out.success && out.report.isNone && out.outcomes.all (·.stored.isNone)

#guard (prepare { setup with mode := .off, capacity := 0 }).builds.length == 1

#guard
  let s := { setup with utcNs := none }
  let out := prepare { s with capacity := requiredCapacity s }
  out.errors == [(.transport, .clocks 4 .nonSetter)] && out.stored == some (reportFor s)

private def cleanKey : CheckKey := (.route 12, "req~ssr-strict-rule-ending-path~2")

#guard (reportFor setup).checks.contains ⟨cleanKey, .passed, []⟩

#guard (reportFor { setup with evidence.graph := none }).skipped == [.graphMembership]

#guard (reportFor { setup with evidence.members := none }).skipped == [.buildEnumeration]

#guard (reportFor { setup with evidence := { evidence with asil := false } }).duties.contains
  "req~ssr-strict-report-duties-overflow-checks~1"

example : ¬ ReportObligation setup { reportFor setup with
    checks := (reportFor setup).checks.filter fun c => c.key != cleanKey } := by
  apply erased_check_fails _ _ cleanKey (by decide)
  simp

example : ¬ ReportObligation setup { reportFor setup with
    duties := ["req~ssr-strict-report-duties-stack-sizing~1"] } := by
  intro h
  have bad := congrArg Report.duties (report_obligation_unique _ _ h)
  exact absurd bad (by decide)

private def noEnding : Route := { route with endingSources := ⟨some none, none⟩ }

#guard modes.all fun m =>
  let s := { setup with routes := [noEnding], mode := m }
  !enters s && (buildsFor s).any (·.error == some (.endingPath 12 noEnding.key)) &&
    (reportFor s).endingPaths == [(12, .absent .undeclared)]

#guard [ExecContext.nativeWork, .nativeCaused, .nativeShared].all fun ctx =>
  (buildRoute .locked { route with endingContext := some (1, ctx) } evidence).error.isSome

#guard
  (buildRoute .locked { route with endingContext := some (2, .eligible) } evidence).error.isSome

#guard
  let r := { noEnding with endingSources := ⟨none, some (some (.declared 1))⟩ }
  r.endingPath == .given (.declared 1) && !r.hasIndependentEnding &&
    (buildRoute .enforce r evidence).error.isSome

#guard
  let r := { noEnding with ownedValues := false }
  r.endingPath == .given .inapplicable && (buildRoute .locked r evidence).error.isNone

#guard
  let r := { noEnding with endingSources := ⟨some (some .inapplicable), none⟩ }
  r.endingPath == .absent .undeclared && (buildRoute .locked r evidence).error.isSome

#guard
  let r := { route with assurance := none, finite := none, sources := [.part 8 3] }
  let e : Evidence := { graph := some [], declared := [.part 8 3] }
  (buildRoute .enforce r e).error.isSome &&
    (buildRoute .enforce { r with sources := [] } e).error.isNone &&
    (sourceTriggers { r with sources := [.package 7 2] } e).isEmpty

private def timingOnly : Route := { route with assurance := none, assessed := none }

private def noCompat : Evidence := { evidence with compatRecords := [] }

#guard modes.all fun m =>
  (buildRoute m timingOnly noCompat).error == some (.unestablished .timing .unsupported)

#guard (buildRoute .report timingOnly noCompat).findings.map Finding.rule ==
  ["req~ssr-strict-rule-package-compat-missing~1"]

#guard modes.all fun m =>
  (buildRoute m { route with finite := none } { evidence with packages := [] }).error.isSome

#guard modes.all fun m =>
  (buildRoute m route { evidence with certificates := [] }).error.isSome &&
    (buildRoute m { route with finite := some (.response 183) } evidence).error.isSome &&
    (buildRoute m route { evidence with members := some [.package 7 2] }).error.isSome

#guard
  let bad := { route with requested.depth := 0 }
  (bad.timingSupport.missing bad .timing evidence).isNone &&
    (bad.assuranceSupport.missing bad .assurance evidence).isNone &&
    modes.all fun m => (buildRoute m bad evidence).error == some .depth

private def helperSetup : Setup :=
  let helperUse := helper (.part 8 3) true
  let kinds := [ResourceGuarantee.cleanup, .recover]
  let deps := kinds.map fun g => (Source.package 7 2, 8, g)
  { setup with
    routes := [{ route with uses := [helperUse] }]
    helperScopes := [8], helperContexts := [(8, [6])], helperParts := [(8, parts)]
    helperPackages := [(8, .package 7 2)]
    contractDependencies := deps, packageDependencies := deps
    guarantees := kinds.map fun g =>
      { release with
        required := false, scope := .helper 8, kind := some .helperLocal
        guarantee := g }
    reachability := kinds.map fun g => ⟨.helper 8, g, 77, [1], [1, 2]⟩
    operations := kinds.flatMap fun g =>
      setup.operations.map fun w => { w with scope := .helper 8, guarantee := g } }

#guard modes.all fun m => enters { helperSetup with mode := m }

#guard (reportFor helperSetup).guarantees.length == 8

#guard [ResourceGuarantee.cleanup, .recover].all fun g =>
  let s := { helperSetup with operations := helperSetup.operations.filter fun w =>
    w.guarantee != g || w.operation != 2 }
  requiredFor s (.helper 8) g && !(requiredFor s (.route 12) g) &&
    gaps s == [(.setup, .guarantee (.helper 8) g (.operation 2))] &&
    modes.all fun m => !enters { s with mode := m }

#guard
  let s := { helperSetup with contractDependencies := [] }
  gapFor s (.helper 8) .recover == some .contract &&
    modes.all fun m => !enters { s with mode := m }

#guard
  let s := { helperSetup with packageDependencies := [] }
  gapFor s (.helper 8) .cleanup == some (.dependency 12) &&
    gapFor { s with routeDependencies := [(12, 8, .cleanup)] } (.helper 8) .cleanup ==
      some .package

#guard
  let a := { helper (.part 8 3) true with kind := .adapter }
  let s := { helperSetup with routes := [{ route with uses := [a] }], guarantees := [] }
  modes.all fun m => !enters { s with mode := m } &&
    (guaranteeRow s (.helper 8) .recover).required && (guaranteeRow s (.helper 8) .cleanup).required

#guard modes.all fun m =>
  let s := { helperSetup with mode := m, helperParts := [(8, [.package 7 2])] }
  !(installedIn s (.helper 8) (.part 8 3)) && !enters s

#guard modes.all fun m =>
  let s := { guarded [release] with mode := m, evidence.members := some [.package 7 2] }
  !(releaseRow s).established && !enters s &&
    gapFor s (.route 12) .release == some (.component (.part 8 3))

#guard !establishedIn setup { release with message := some 78 }

#guard !establishedIn setup { release with covered := some [99], closure := some [81, 82] }

#guard !establishedIn { setup with
  operations := setup.operations.map fun w => { w with releaser := .extension "other" } } release

#guard !establishedIn { setup with operations := setup.operations.take 1 } release

#guard
  let absent := { release with kind := none }
  let s := guarded [absent]
  let fields := (releaseRow s).fields
  fields.kind == .missing && fields.covered == .verbatim [1] &&
    fields.closure == .verbatim [1, 2] && !establishedIn s absent &&
    gapFor s (.route 12) .release == some .missingField &&
    (releaseRow (guarded [release, absent])).fields.kind == .ambiguous &&
    (releaseRow (guarded [absent, release])).fields.kind == .ambiguous

#guard
  let d := { release with kind := none, covered := none }
  let row := releaseRow (guarded [d])
  !row.established && row.fields.kind == .missing && row.fields.covered == .missing &&
    row.fields.closure == .verbatim [1, 2]

private def scalePeer : Route :=
  let q := { qos with timing := some { timing with clock.nsPerTick := 2 } }
  { route with requested := q, offered := q, key := 20, budget := none }

#guard
  let a := { route with budget := some 1084 }
  [[a, scalePeer], [scalePeer, a]].all fun rs =>
    let s := { setup with routes := rs }
    (buildsFor s).all (·.error.isSome) && (setupErrors s).length == 1 &&
      (allFindings s).map (fun f => (f.budget, f.endpoints.map EndpointBound.key)) ==
        [(some 1084, [20])] &&
      (allFindings { s with mode := .report }).map Finding.rule ==
        ["req~ssr-detection-bound-reported~2"] && enters { s with mode := .report }

#guard [Mode.report, .enforce, .locked].all fun m =>
  let r := reportFor { setup with mode := m, routes := [route, scalePeer] }
  r.findings.length == 1 && r.findings.all fun f =>
    f.rule == budgetRule m && f.requirements.all (fun sid => r.items.any (·.sid == sid)) &&
      r.checks.any (fun row => row.outcome == .failed && row.findings.contains f)

#guard routeBudget [{ route with budget := some 1200 }, { scalePeer with budget := some 700 }]
  12 == some 1200

#guard (buildRoute .locked { scalePeer with budget := some 1084 } evidence).error.isNone

#guard (buildRoute .locked { scalePeer with budget := some 1083 } evidence).error.isSome

#guard
  let a := { neitherEndpoint with key := 20, requested.depth := 0 }
  [[a, neitherEndpoint], [neitherEndpoint, a]].all fun rs =>
    let s := { setup with routes := rs }
    (allFindings s).map Finding.keys == [[20, 22]] &&
      (setupErrors s).contains (.route 12, .depth) &&
      (setupErrors s).any fun e => match e.2 with
        | .policy f => f.keys == [20, 22]
        | _ => false

#guard
  let s := { setup with routes := [neitherEndpoint, { route with detector := true }] }
  (allFindings s).isEmpty && detectorRefusals s.routes == [(.route 12, .detectorDeadline [] [22])]

#guard
  let s := { setup with routes := [neitherEndpoint], evidence.level := none }
  enters s && (allFindings s).map Finding.rule == ["req~ssr-strict-report-warnings~1"]

#guard !enters { setup with routes := [neitherEndpoint], evidence.asil := false }

#guard
  let bad := { route with assuranceSupport.record := .given (.package 7 2, .failed) }
  let rep := reportFor { setup with routes := [bad] }
  rep.scopes.map ScopeRow.assessed == [some .asilB] && rep.scopes.all ScopeRow.unassessed

#guard (reportFor { setup with placed := false }).scopes.all ScopeRow.unassessed

#guard !(reportFor setup).scopes.any ScopeRow.unassessed && (reportFor setup).processUnassessed

#guard !(reportFor { setup with evidence.processCertificates := evidence.certificates
  }).processUnassessed

#guard
  let rep := reportFor { setup with evidence.packages := [] }
  rep.packages.isEmpty && rep.classes == [⟨.route 12, some (7, 2), none, .gap⟩]

#guard (reportFor setup).classes == [⟨.route 12, some (7, 2), some (7, 2), .supported⟩]

#guard (reportFor (packaged [{ pkgSupported with authority := some (.extension "c") }]
  [{ compat with releaser := .extension "c" }])).classes.map Combination.authority ==
    [.extension "c"]

#guard
  let warn := fun t => (allFindings { setup with utcNs := t, releaseDay := 1 }).map Finding.rule
  warn none == [] && warn (some 86399999999999) == ["req~ssr-strict-report-warning-early-clock~2"]
    && warn (some 86400000000000) == [] && warn (some 86400000000001) == []

#guard
  let sid := "req~ssr-strict-report-warning-no-restart-path~1"
  let s := { setup with
    repository := "R2", evidence.restartMissing := true, adopted := [sid]
    statuses := [⟨"R1", sid, 1, some "Adopted"⟩] }
  statusAt "R2" [⟨"R2", sid, 2, some "Adopted"⟩] sid == ⟨"R2", sid, 1, some "Draft"⟩ &&
  (reportFor s).items.contains ⟨"R2", sid, 1, some "Draft"⟩ &&
    (reportFor { s with repository := "R1", adopted := [] }).items.contains
      ⟨"R1", sid, 1, some "Adopted"⟩

#guard
  let a := { helper (.part 8 3) true with kind := .adapter }
  let s := { helperSetup with
    routes := [{ noEnding with ownedValues := false }], evidence.uses := [a] }
  !enters s && (reportFor s).endingPaths == [(12, .absent .undeclared)] &&
    (reportFor s).dependencies.all (!·.admitted) &&
    (reportFor s).guarantees.all (!·.admitted) &&
    (guaranteeRow s (.helper 8) .recover).established

#guard
  let s := { helperSetup with routeDependencies := [(12, 8, .release)] }
  requiredFor s (.helper 8) .release && !(requiredFor s (.route 12) .release) &&
    (reportFor s).dependencies.length == 3 && modes.all fun m => !enters { s with mode := m }

#guard
  let s := { withHelper [6] [6] [6] with helperPackages := [(41, .package 7 99)] }
  modes.all fun m => !enters { s with mode := m }

#guard
  let s := guarded [{ release with covered := some [] }]
  (releaseRow s).fields.covered == .verbatim [] &&
    (reportFor s).findings.any fun f => f.resource == some (.route 12, .release) &&
      f.rule == "req~ssr-strict-rule-policy-conflict~2"

#guard
  let s := { setup with
    evidence.graph := some [.part 8 3], evidence.members := some (.part 9 1 :: parts) }
  !enters s && enters { s with evidence.outside := [.part 9 1] }

#guard
  let rep := reportFor { setup with evidence.graph := none }
  rep.unrun.contains (.setup, membershipRule) &&
    !(rep.checks.any (·.key.2 == membershipRule)) && rep.observation == observationLimits

#guard
  let s := { helperSetup with
    routes := [], evidence.packages := [], evidence.uses := [helper (.part 8 3) true] }
  (reportFor s).classes == [⟨.helper 8, some (7, 2), none, .gap⟩] &&
    (allFindings s).any (·.rule == "req~ssr-strict-rule-package-unoffered~1")

#guard
  let adopted : ItemStatus := ⟨"R", survivorFinding.rule, 3, some "Adopted"⟩
  let g : GroupCall := ⟨.locked, [], [42], 0, "R", [adopted]⟩
  let c := requiredGroupCapacity g
  (enterGroup { g with capacity := c - 1 }).preflight == some .storage &&
    (enterGroup { g with capacity := c }).report.any fun rep =>
      rep.duties == basicDuties && rep.items.contains adopted && groupRows rep == c

#guard (buildRoute .locked neitherEndpoint evidence []).error.isSome

#guard (buildRoute .locked (slow 19) evidence []).error.isSome

/-- Route 12 requesting both an unestablished recovery claim and an unestablished throughput
claim. -/
private def dualClaimRoute : Route :=
  { route with recovery := some 10, throughput := some 4 }

/-- Route 12 requesting only an unestablished recovery claim. -/
private def recoveryOnlyRoute : Route := { route with recovery := some 10 }

/-- Route 12 requesting only an unestablished throughput claim. -/
private def throughputOnlyRoute : Route := { route with throughput := some 4 }

/-- Route 12 with zero depth plus both recovery and throughput claims. -/
private def depthAndDualRoute : Route :=
  { dualClaimRoute with requested.depth := 0, offered.depth := 0 }

/-- Report-mode setup with both unestablished claims on route 12. -/
private def dualClaimSetup : Setup := { setup with mode := .report, routes := [dualClaimRoute] }

-- Both claims named, first cause preserved for control flow, fits requiredCapacity.
#guard (buildRoute .report dualClaimRoute evidence).error = some (.recovery 10)

#guard buildErrors dualClaimSetup = [(.route 12, .recovery 10), (.route 12, .throughput 4)]

#guard modes.all fun m =>
  let s := { dualClaimSetup with mode := m }
  (prepare s).errors == [(.route 12, .recovery 10), (.route 12, .throughput 4)] &&
    (advance (.init 0) (.enter 0 s) ==
      (.init 1, some ⟨.route 12, .recovery 10, none, .setter .claimSupport, []⟩))

#guard (prepare dualClaimSetup).stored.any fun r =>
  r.refusals == [(.route 12, .recovery 10), (.route 12, .throughput 4)] &&
    r.claims.contains ⟨12, 19, .recovery 10, route.recoverySupport, false⟩ &&
    r.claims.contains ⟨12, 19, .throughput 4, route.throughputSupport, false⟩ &&
    rows r ≤ requiredCapacity dualClaimSetup

#guard
  let c := requiredCapacity dualClaimSetup
  prepare { dualClaimSetup with capacity := c - 1 } ==
      ⟨[], [(.setup, .storage)], none, none, []⟩ &&
    (prepare { dualClaimSetup with capacity := c }).stored.isSome

-- Single recovery claim alone, single throughput claim alone, and neither (control).
#guard buildErrors { setup with mode := .report, routes := [recoveryOnlyRoute] } =
  [(.route 12, .recovery 10)]

#guard buildErrors { setup with mode := .report, routes := [throughputOnlyRoute] } =
  [(.route 12, .throughput 4)]

#guard buildErrors { setup with mode := .report } = []

#guard enters { setup with mode := .report }

-- Earlier ordinary failure (.depth) does not mask either named claim refusal and still fits C.
#guard
  let s := { setup with mode := .report, routes := [depthAndDualRoute] }
  buildErrors s == [(.route 12, .depth), (.route 12, .recovery 10), (.route 12, .throughput 4)] &&
    rows (reportFor s) ≤ requiredCapacity s

-- Route 12 zero depth preserves route + setter; provider check failure
-- preserves distinct provider IDs + setter; unreadable clock preserves provider + non-setter.
/-- Route 12 with zero depth. -/
private def zeroDepthRoute : Route := { route with requested.depth := 0, offered.depth := 0 }

#guard advance (.init 0) (.enter 0 { setup with routes := [zeroDepthRoute] }) =
  (.init 1, some ⟨.route 12, .depth, none, .setter .queueDepth, []⟩)

#guard
  let p4 :=
    advance (.init 0) (.enter 0 { setup with check := { setup.check with passed := false } })
  let p17 := advance (.init 0) (.enter 0 { setup with provider := 17 })
  p4 == (.init 1, some ⟨.transport, .providerFailed 4 .providerSetter, some 4,
      .setter .clockProvider, []⟩) &&
    p17 == (.init 1, some ⟨.transport, .providerFailed 17 .providerSetter, some 17,
      .setter .clockProvider, []⟩) &&
    p4 != p17

#guard advance (.init 0) (.enter 0 { setup with utcNs := none }) =
  (.init 1, some ⟨.transport, .clocks 4 .nonSetter, some 4, .nonSetter .clockUnreadable, []⟩)

-- C-1 report shortage vs post-preflight placement failure vs Off bypass.
#guard
  let unplaced := { setup with placed := false }
  let c := requiredCapacity unplaced
  let aShort := advance (.init 0) (.enter 0 { unplaced with capacity := c - 1 })
  let aPlace := advance (.init 0) (.enter 0 { unplaced with capacity := c })
  let aOff := advance (.init 0) (.enter 0 { unplaced with mode := .off, capacity := 0 })
  aShort == (.init 1, some ⟨.setup, .storage, none, .setter .reportCapacity, []⟩) &&
    aPlace == (.init 1, some ⟨.transport, .storage, none, .nonSetter .placementFailed, []⟩) &&
    aOff == (.init 1, some ⟨.transport, .storage, none, .nonSetter .placementFailed, []⟩) &&
    aShort != aPlace &&
    (prepare { unplaced with capacity := c - 1 }).builds.isEmpty &&
    (prepare { unplaced with capacity := c - 1 }).stored.isNone &&
    (prepare { unplaced with capacity := c }).stored.isSome &&
    (prepare { unplaced with mode := .off, capacity := 0 }).report.isNone

/-- Refusing both claims names both failures and keeps recovery as the primary cause.
The diagnostics distinguish route 12 depth, provider identity, insufficient report capacity
and physical placement failure. -/
theorem saf03_and_saf06_witnesses :
    let unplaced := { setup with placed := false }
    let c := requiredCapacity unplaced
    buildErrors dualClaimSetup = [(.route 12, .recovery 10), (.route 12, .throughput 4)] ∧
    advance (.init 0) (.enter 0 dualClaimSetup) =
      (.init 1, some ⟨.route 12, .recovery 10, none, .setter .claimSupport, []⟩) ∧
    advance (.init 0) (.enter 0 { setup with routes := [zeroDepthRoute] }) =
      (.init 1, some ⟨.route 12, .depth, none, .setter .queueDepth, []⟩) ∧
    advance (.init 0) (.enter 0 { setup with provider := 17 }) =
      (.init 1, some ⟨.transport, .providerFailed 17 .providerSetter, some 17,
        .setter .clockProvider, []⟩) ∧
    (advance (.init 0) (.enter 0 { unplaced with capacity := c - 1 })).2 ≠
    (advance (.init 0) (.enter 0 { unplaced with capacity := c })).2 := by
  decide +kernel

/-- Resources with all three sealed dispositions plus one non-owned/transferred resource. -/
private def w0cResources : List SetupResource :=
  [ ⟨21, .returned, true, false⟩,
    ⟨22, .destroyed, true, false⟩,
    ⟨23, .retained, true, true⟩,
    ⟨24, .destroyed, false, false⟩ ]

/-- Ended group phase snapshot for external-supervisor restart witness. -/
private def w0cEndedGroup : List Phase := [.running [route], .safeStop [route]]

/-- External-supervisor whole-domain termination witness for `w0cEndedGroup`. -/
private def w0cEndedWitness : SupervisorDomainEnd w0cEndedGroup :=
  { domain := ⟨9, 1, w0cEndedGroup, [⟨1, true⟩, ⟨2, true⟩], [3, 6]⟩,
    coversWholeDomain := rfl,
    participantsUnique := by decide,
    coversParticipants := by decide,
    domainEnded := rfl,
    historyCoversLive := by intro n hn; simp [w0cEndedGroup] at hn,
    historyPerMember := by decide,
    nextIncarnation := 2,
    freshIncarnation := by decide,
    freshToken := 7,
    tokenFresh := by intro n hn; simp at hn; omega }

/-- Concrete witness theorem: strict-build lock refuses `Off`/`Report`/`Enforce`
across `prepare`/`advance`/`enterGroup` while admitting `Locked`; completes every
pre-established disposition for owned resources with zero unaccounted resources;
restarts a whole terminated domain with fresh incarnation/tokens while an unterminated
participant yields `wholeDomainEnded = false`. -/
theorem w0c_safety_witnesses :
    let lockedOff := { setup with locked := true, mode := .off, capacity := 0 }
    let lockedRep := { setup with locked := true, mode := .report }
    let lockedEnf := { setup with locked := true, mode := .enforce }
    let lockedOk := setup.withSelection .locked
    let badOwned :=
      { setup with check := { setup.check with passed := false }, ownedResources := w0cResources }
    let expectedDisp : List DispositionRecord :=
      [ ⟨21, .returned, true, false, false⟩,
        ⟨22, .destroyed, true, false, false⟩,
        ⟨23, .retained, true, false, false⟩ ]
    let liveDomain : ResetDomain := ⟨9, 1, w0cEndedGroup, [⟨1, true⟩, ⟨2, false⟩], [3, 6]⟩
    (prepare lockedOff).builds = [] ∧
    (prepare lockedOff).errors = [(.setup, .policy strictLockFinding)] ∧
    (prepare lockedRep).errors = [(.setup, .policy strictLockFinding)] ∧
    (prepare lockedEnf).errors = [(.setup, .policy strictLockFinding)] ∧
    (prepare lockedOk).errors = [] ∧
    advance (.init 0) (.enter 0 badOwned) =
      (.init 1, some ⟨.transport, .providerFailed 4 .providerSetter, some 4,
        .setter .clockProvider, expectedDisp⟩) ∧
    unaccountedOwned w0cResources expectedDisp = [] ∧
    dispositionCount 22 expectedDisp = 1 ∧
    dispositionCount 24 expectedDisp = 0 ∧
    liveDomain.wholeDomainEnded = false ∧
    restartGroup w0cEndedGroup w0cEndedWitness = [.init 7, .init 7] := by
  decide +kernel

/-- Custom-platform setup naming no contract-test evidence. -/
private def customUnnamed (m : Mode) : Setup :=
  { setup with mode := m, customPlatform := true, customEvidence := none }

/-- Custom-platform setup naming concrete contract-test evidence. -/
private def customNamed (m : Mode) : Setup :=
  { setup with mode := m, customPlatform := true, customEvidence := some "plat-contract-v1" }

-- Off exempts strict checks; Report records the finding without refusing; Enforce and Locked
-- refuse missing or blank evidence and admit a named control; non-custom setups stay unchanged.
#guard enters (customUnnamed .off) && (allFindings (customUnnamed .off)).isEmpty &&
  (plannedKeys (customUnnamed .off)).isEmpty

#guard
  let s := customUnnamed .report
  let key : CheckKey := (.setup, "req~ssr-strict-rule-custom-platform~1")
  enters s && (plannedKeys s).contains key &&
    (reportFor s).findings.contains customPlatformFinding &&
    (reportFor s).checks.contains ⟨key, .failed, [customPlatformFinding]⟩ &&
    (reportFor s).duties.contains "req~ssr-strict-report-duties-custom-platform~1" &&
    (reportFor s).duties.contains
      "req~ssr-strict-report-duties-custom-platform-contract-test~1" &&
    rows (reportFor s) ≤ requiredCapacity s

#guard [Mode.enforce, .locked].all fun m =>
  let sNone := customUnnamed m
  let sBlank := { sNone with customEvidence := some "" }
  let sOk := customNamed m
  let key : CheckKey := (.setup, "req~ssr-strict-rule-custom-platform~1")
  let gBad : GroupCall := ⟨m, [⟨1, 1, 1, sNone⟩], [], 8192, setup.repository, setup.statuses⟩
  let gOk : GroupCall := ⟨m, [⟨1, 1, 1, sOk⟩], [], 8192, setup.repository, setup.statuses⟩
  (prepare sNone).errors == [(.setup, .policy customPlatformFinding)] &&
    (prepare sBlank).errors == [(.setup, .policy customPlatformFinding)] &&
    (prepare sNone).stored.any (fun r => r.findings.contains customPlatformFinding) &&
    !(enterGroup gBad).success &&
    enters sOk && (enterGroup gOk).success &&
    (reportFor sOk).checks.contains ⟨key, .passed, []⟩ &&
    (reportFor sOk).duties.contains "req~ssr-strict-report-duties-custom-platform~1" &&
    (reportFor sOk).duties.contains
      "req~ssr-strict-report-duties-custom-platform-contract-test~1"

-- Non-custom setup invariance: `findingBound` and `requiredCapacity` unchanged.
#guard modes.all fun m =>
  let s := { setup with mode := m, customPlatform := false }
  findingBound s == findingBound { s with customEvidence := some "ignored" } &&
    requiredCapacity s == requiredCapacity { s with customEvidence := some "ignored" }

-- Reverses `Deep22.customInput`: customPlatform now changes both `allFindings` and `setupErrors`.
#guard allFindings { setup with customPlatform := true } ≠
  allFindings { setup with customPlatform := false }

#guard setupErrors { setup with customPlatform := true } ≠
  setupErrors { setup with customPlatform := false }

/-- Concrete witness theorem: `Off` exempts, `Report` records without
refusing, `Enforce` and `Locked` refuse missing/blank evidence and admit named evidence, and
non-custom `findingBound`/`requiredCapacity` stay invariant. -/
theorem w0c2_saf01_witnesses :
    enters (customUnnamed .off) = true ∧
    enters (customUnnamed .report) = true ∧
    customPlatformFinding ∈ (reportFor (customUnnamed .report)).findings ∧
    (prepare (customUnnamed .enforce)).errors = [(.setup, .policy customPlatformFinding)] ∧
    (prepare (customUnnamed .locked)).errors = [(.setup, .policy customPlatformFinding)] ∧
    (prepare { customUnnamed .locked with customEvidence := some "" }).errors =
      [(.setup, .policy customPlatformFinding)] ∧
    enters (customNamed .enforce) = true ∧
    enters (customNamed .locked) = true ∧
    findingBound setup = findingBound { setup with customEvidence := some "ignored" } ∧
    requiredCapacity setup = requiredCapacity { setup with customEvidence := some "ignored" } := by
  decide +kernel

/-- Unreadable wall-clock setup for provider `p` with matching provider check. -/
private def unreadableProvider (m : Mode) (p : Nat)
    (diag : ClockDiagnosis := .nonSetter) : Setup :=
  { setup with mode := m, provider := p, utcNs := none,
               check := ⟨p, setup.contract, true⟩, clockReadDiagnosis := diag }

/-- Failed time-provider check setup for provider `p` with readable wall clock. -/
private def failedProvider (m : Mode) (p : Nat)
    (diag : ClockDiagnosis := .providerSetter) : Setup :=
  { setup with mode := m, provider := p, check := ⟨p, setup.contract, false⟩,
               providerCheckDiagnosis := diag }

-- Reverses `Deep22.clockIdentity`: providers 4 vs 5 with `utcNs = none` produce distinct
-- `coreErrors`, `prepare` errors, `attemptMember` errors, `enterGroup` outcomes, and `advance`
-- diagnostics in all four modes, while staying distinct from provider-check failure.
#guard modes.all fun m =>
  let s4 := unreadableProvider m 4
  let s5 := unreadableProvider m 5
  let f4 := failedProvider m 4
  let f5 := failedProvider m 5
  let g4 : GroupCall := ⟨m, [⟨1, 0, 0, s4⟩], [], 4096, setup.repository, []⟩
  let g5 : GroupCall := ⟨m, [⟨1, 0, 0, s5⟩], [], 4096, setup.repository, []⟩
  coreErrors s4 == [(.transport, .clocks 4 .nonSetter)] &&
    coreErrors s5 == [(.transport, .clocks 5 .nonSetter)] &&
    coreErrors s4 != coreErrors s5 &&
    (prepare s4).errors == [(.transport, .clocks 4 .nonSetter)] &&
    (prepare s5).errors == [(.transport, .clocks 5 .nonSetter)] &&
    (enterGroup g4).outcomes.map GroupOutcome.errors == [[(.transport, .clocks 4 .nonSetter)]] &&
    (enterGroup g5).outcomes.map GroupOutcome.errors == [[(.transport, .clocks 5 .nonSetter)]] &&
    (enterGroup g4).outcomes != (enterGroup g5).outcomes &&
    (advance (.init 0) (.enter 0 s4)).2 != (advance (.init 0) (.enter 0 s5)).2 &&
    coreErrors f4 == [(.transport, .providerFailed 4 .providerSetter)] &&
    coreErrors f5 == [(.transport, .providerFailed 5 .providerSetter)] &&
    coreErrors f4 != coreErrors f5 &&
    coreErrors s4 != coreErrors f4

-- Both sealed diagnosis alternatives (`.nonSetter` and `.providerSetter`) work cleanly.
#guard
  let sNon := unreadableProvider .locked 4 .nonSetter
  let sSet := unreadableProvider .locked 4 .providerSetter
  let fSet := failedProvider .locked 4 .providerSetter
  let fNon := failedProvider .locked 4 .nonSetter
  advance (.init 0) (.enter 0 sNon) ==
      (.init 1, some ⟨.transport, .clocks 4 .nonSetter, some 4,
        .nonSetter .clockUnreadable, []⟩) &&
    advance (.init 0) (.enter 0 sSet) ==
      (.init 1, some ⟨.transport, .clocks 4 .providerSetter, some 4,
        .setter .clockProvider, []⟩) &&
    advance (.init 0) (.enter 0 fSet) ==
      (.init 1, some ⟨.transport, .providerFailed 4 .providerSetter, some 4,
        .setter .clockProvider, []⟩) &&
    advance (.init 0) (.enter 0 fNon) ==
      (.init 1, some ⟨.transport, .providerFailed 4 .nonSetter, some 4,
        .nonSetter .providerUnavailable, []⟩) &&
    coreErrors sNon != coreErrors sSet && coreErrors fSet != coreErrors fNon

/-- Concrete witness theorem: providers 4 and 5 produce distinct
`coreErrors` and `advance` errors across modes, unreadability stays distinct from provider-check
failure, and both setter and non-setter diagnosis alternatives are faithfully preserved. -/
theorem w0c2_saf03_witnesses :
    coreErrors (unreadableProvider .locked 4) = [(.transport, .clocks 4 .nonSetter)] ∧
    coreErrors (unreadableProvider .locked 5) = [(.transport, .clocks 5 .nonSetter)] ∧
    coreErrors (unreadableProvider .locked 4) ≠ coreErrors (unreadableProvider .locked 5) ∧
    coreErrors (failedProvider .locked 4) = [(.transport, .providerFailed 4 .providerSetter)] ∧
    coreErrors (failedProvider .locked 5) = [(.transport, .providerFailed 5 .providerSetter)] ∧
    coreErrors (unreadableProvider .locked 4) ≠ coreErrors (failedProvider .locked 4) ∧
    advance (.init 0) (.enter 0 (unreadableProvider .locked 5 .providerSetter)) =
      (.init 1, some ⟨.transport, .clocks 5 .providerSetter, some 5,
        .setter .clockProvider, []⟩) := by
  decide +kernel

/-- Route 12 differing from offered capability only on `QoS.depth`. -/
private def mismatchDepth : Route :=
  { route with requested := { qos with depth := 2 } }

/-- Route 12 differing from offered capability only on `QoS.priority`. -/
private def mismatchPriority : Route :=
  { route with requested := { qos with priority := .cs5 } }

/-- Route 12 differing from offered capability only on `QoS.reliable`. -/
private def mismatchReliable : Route :=
  { route with requested := { qos with reliable := false } }

/-- Route 12 differing from offered capability only on `QoS.history`. -/
private def mismatchHistory : Route :=
  { route with requested := { qos with history := 1 } }

/-- Route 12 differing from offered capability only on `QoS.dropOldest`. -/
private def mismatchDropOldest : Route :=
  { route with requested := { qos with dropOldest := true } }

/-- Route 12 differing from offered capability only on `QoS.timing`. -/
private def mismatchTiming : Route :=
  { route with requested := { qos with timing := some { timing with deadline := 1025 } } }

/-- Route 12 differing from offered capability only on `QoS.eventOnly` (both `timing := none`). -/
private def mismatchEventOnly : Route :=
  let base := { qos with timing := none }
  { route with requested := { base with eventOnly := true },
               offered := { base with eventOnly := false },
               finite := none, detector := false }

-- Seven distinct-cause guards (one per `QoS` field) across `ordinary`, `buildRoute`, `prepare`,
-- `enterGroup`, and `advance` in all four modes (reverses
-- `Deep22.settingCollision`).
#guard modes.all fun m =>
  let s := { setup with mode := m, routes := [mismatchDepth] }
  ordinary mismatchDepth evidence == some (.qosMismatch [.depth]) &&
    (prepare s).errors == [(.route 12, .qosMismatch [.depth])] &&
    advance (.init 0) (.enter 0 s) ==
      (.init 1, some ⟨.route 12, .qosMismatch [.depth], none, .setter (.qosSettings [.depth]), []⟩)

#guard modes.all fun m =>
  let s := { setup with mode := m, routes := [mismatchPriority] }
  ordinary mismatchPriority evidence == some (.qosMismatch [.priority]) &&
    (prepare s).errors == [(.route 12, .qosMismatch [.priority])] &&
    advance (.init 0) (.enter 0 s) ==
      (.init 1, some ⟨.route 12, .qosMismatch [.priority], none,
        .setter (.qosSettings [.priority]), []⟩)

#guard modes.all fun m =>
  let s := { setup with mode := m, routes := [mismatchReliable] }
  ordinary mismatchReliable evidence == some (.qosMismatch [.reliable]) &&
    (prepare s).errors == [(.route 12, .qosMismatch [.reliable])] &&
    advance (.init 0) (.enter 0 s) ==
      (.init 1, some ⟨.route 12, .qosMismatch [.reliable], none,
        .setter (.qosSettings [.reliable]), []⟩)

#guard modes.all fun m =>
  let s := { setup with mode := m, routes := [mismatchHistory] }
  ordinary mismatchHistory evidence == some (.qosMismatch [.history]) &&
    (prepare s).errors == [(.route 12, .qosMismatch [.history])] &&
    advance (.init 0) (.enter 0 s) ==
      (.init 1, some ⟨.route 12, .qosMismatch [.history], none,
        .setter (.qosSettings [.history]), []⟩)

#guard modes.all fun m =>
  let s := { setup with mode := m, routes := [mismatchDropOldest] }
  ordinary mismatchDropOldest evidence == some (.qosMismatch [.dropOldest]) &&
    (prepare s).errors == [(.route 12, .qosMismatch [.dropOldest])] &&
    advance (.init 0) (.enter 0 s) ==
      (.init 1, some ⟨.route 12, .qosMismatch [.dropOldest], none,
        .setter (.qosSettings [.dropOldest]), []⟩)

#guard modes.all fun m =>
  let s := { setup with mode := m, routes := [mismatchTiming] }
  ordinary mismatchTiming evidence == some (.qosMismatch [.timing]) &&
    (prepare s).errors == [(.route 12, .qosMismatch [.timing])] &&
    advance (.init 0) (.enter 0 s) ==
      (.init 1, some ⟨.route 12, .qosMismatch [.timing], none,
        .setter (.qosSettings [.timing]), []⟩)

#guard modes.all fun m =>
  let s := { setup with mode := m, routes := [mismatchEventOnly] }
  ordinary mismatchEventOnly evidence == some (.qosMismatch [.eventOnly]) &&
    (prepare s).errors == [(.route 12, .qosMismatch [.eventOnly])] &&
    advance (.init 0) (.enter 0 s) ==
      (.init 1, some ⟨.route 12, .qosMismatch [.eventOnly], none,
        .setter (.qosSettings [.eventOnly]), []⟩)

-- All 7 single-field causes are pairwise distinct and distinct from `Cause.capability`; mixed-mode
-- `enterGroup` still produces untouched nullary `some .capability`; multi-field mismatch lists all.
#guard
  let allSeven :=
    [mismatchDepth, mismatchPriority, mismatchReliable, mismatchHistory,
     mismatchDropOldest, mismatchTiming, mismatchEventOnly]
  let causes := allSeven.filterMap fun r => ordinary r evidence
  let setters := [QoSSetting.depth, .priority, .reliable, .history, .dropOldest, .timing,
    .eventOnly].map QoSSetting.setter
  let mixed : GroupCall :=
    ⟨.locked, [⟨1, 0, 0, { setup with mode := .report }⟩], [], 4096, setup.repository, []⟩
  causes.length == 7 && causes.eraseDups.length == 7 &&
    !causes.contains .capability &&
    setters.eraseDups.length == 7 &&
    (enterGroup mixed).preflight == some .capability &&
    ordinary { route with requested := { qos with depth := 2, priority := .cs5 } } evidence ==
      some (.qosMismatch [.depth, .priority])

/-- Concrete witness theorem: all seven `QoS`
fields produce distinct named `Cause.qosMismatch` refusals through `ordinary`, `buildRoute`,
`prepare`, and `advance`, while `enterGroup`'s mixed-mode branch keeps nullary `.capability`. -/
theorem w0c2_saf02_witnesses :
    let allSeven :=
      [mismatchDepth, mismatchPriority, mismatchReliable, mismatchHistory,
       mismatchDropOldest, mismatchTiming, mismatchEventOnly]
    let causes := allSeven.filterMap fun r => ordinary r evidence
    let mixed : GroupCall :=
      ⟨.locked, [⟨1, 0, 0, { setup with mode := .report }⟩], [], 4096, setup.repository, []⟩
    causes =
      [.qosMismatch [.depth], .qosMismatch [.priority], .qosMismatch [.reliable],
       .qosMismatch [.history], .qosMismatch [.dropOldest], .qosMismatch [.timing],
       .qosMismatch [.eventOnly]] ∧
    causes.eraseDups.length = 7 ∧
    (enterGroup mixed).preflight = some .capability ∧
    advance (.init 0) (.enter 0 { setup with routes := [mismatchDepth] }) =
      (.init 1, some ⟨.route 12, .qosMismatch [.depth], none,
        .setter (.qosSettings [.depth]), []⟩) := by
  decide +kernel

/-- A strict-build image whose deployment data selects `Enforce`. -/
private def rtLockEnf : Setup := { setup with locked := true, mode := .enforce }

/-- Refused fixture (failed provider check) carrying owned resources. -/
private def rtRefused (rs : List SetupResource) : Setup :=
  { setup with check := { setup.check with passed := false }, ownedResources := rs }

/-- The strict-lock finding and SID are in the report, no check passes and
no build runs, in `prepare` and in the report. -/
theorem rtfix_cl4a_report_blocked :
    let r := reportFor rtLockEnf
    let a := prepare rtLockEnf
    r.findings.contains strictLockFinding = true ∧
    (r.items.map ItemStatus.sid).contains "req~ssr-strict-lock-deployment-data-refused~1" = true ∧
    r.checks.all (fun c => c.outcome == .failed) = true ∧ r.checks ≠ [] ∧
    a.builds = [] ∧ r.builds = [] ∧
    a.errors.head? = some (.setup, .policy strictLockFinding) := by
  decide +kernel

/-- A mixed-lock `Enforce` group and a uniformly locked `Enforce` group
are both refused before any member runs. -/
theorem rtfix_cl4a_group_blocked :
    let m1 : GroupMember := ⟨1, 1, 1, { setup with locked := false, mode := .enforce }⟩
    let m2 : GroupMember := ⟨2, 1, 1, { setup with locked := true, mode := .enforce }⟩
    let mixed : GroupCall := ⟨.enforce, [m1, m2], [], 16384, setup.repository, setup.statuses⟩
    let allLocked : GroupCall :=
      ⟨.enforce, [m2, { m1 with setup := { m1.setup with locked := true } }], [], 16384,
        setup.repository, setup.statuses⟩
    (enterGroup mixed).outcomes.map GroupOutcome.phase = [.running [route], .init 2] ∧
    enterGroupLocked mixed = ⟨[], false, some .capability, none⟩ ∧
    enterGroupLocked allLocked = ⟨[], false, some (.policy strictLockFinding), none⟩ := by
  decide +kernel

/-- Re-selecting `Off` on a locked setup keeps the lock and refuses entry; the
image-bound constructor admits only the image's own state. -/
theorem rtfix_rt12_withSelection_blocked :
    let a := setup.withSelection .locked
    let b := a.withSelection .off
    b.locked = true ∧ b.mode = .off ∧
    (prepare b).errors.head? = some (.setup, .policy strictLockFinding) ∧
    (advance (.init 0) (.enter 0 b)).1 = .init 1 ∧
    (prepare a).errors = [] := by
  decide +kernel

/-- Whitespace-only evidence keeps the custom-platform finding and
refuses `Enforce` and `Locked`; `Report` records it without refusing; a real name clears it. -/
theorem rtfix_cl4b_whitespace_blocked :
    let ws := fun (m : Mode) (ev : String) =>
      { setup with mode := m, customPlatform := true, customEvidence := some ev }
    customPlatformFindings (ws .locked "   ") = [customPlatformFinding] ∧
    customPlatformFindings (ws .enforce "\t\n") = [customPlatformFinding] ∧
    (prepare (ws .locked "   ")).errors ≠ [] ∧
    (prepare (ws .enforce "\t\n")).errors ≠ [] ∧
    (advance (.init 1) (.enter 1 (ws .locked "   "))).1 = .init 2 ∧
    (reportFor (ws .report " ")).findings.contains customPlatformFinding = true ∧
    customPlatformFindings (ws .enforce "plat-contract-v1") = [] ∧
    customPlatformFindings (ws .off "   ") = [] := by
  decide +kernel

/-- Acknowledgements and authorities: whitespace provenance never completes
an acknowledgement or names a releaser. -/
theorem rtfix_cl4b_ack_authority_blocked :
    let dev : Issue := ⟨.part 8 3, 42, 2, some 5, false, [1]⟩
    let blankAck : Ack :=
      { source := .part 8 3, id := 42, revision := 2,
        reference := " ", approver := "\t", date := "\n" }
    blankAck.complete = false ∧ current dev blankAck = false ∧
    Authority.valid (.extension "   ") = false ∧
    PackageRow.classify ⟨7, 2, some (.extension " \t"), [], [], [], []⟩ = .unauthorized := by
  decide +kernel

/-- A duplicated owned identity is destroyed once and fully accounted. -/
theorem rtfix_rt04_double_destroy_blocked :
    let r : SetupResource := ⟨7, .destroyed, true, false⟩
    let s := rtRefused [r, r]
    (prepare s).dispositions = [⟨7, .destroyed, true, false, false⟩] ∧
    dispositionCount 7 (prepare s).dispositions = 1 ∧
    unaccountedOwned s.ownedResources (prepare s).dispositions = [] ∧
    (advance (.init 0) (.enter 0 s)).2.map AdvanceError.dispositions =
      some [⟨7, .destroyed, true, false, false⟩] := by
  decide +kernel

/-- Conflicting duplicate statements execute nothing and are both reported unaccounted. -/
theorem rtfix_rt04_conflicting_duplicate_visible :
    let a : SetupResource := ⟨7, .destroyed, true, false⟩
    let b : SetupResource := ⟨7, .returned, true, false⟩
    let s := rtRefused [a, b]
    (prepare s).dispositions = [] ∧
    unaccountedOwned s.ownedResources (prepare s).dispositions = [a, b] ∧
    inventoryValid s.ownedResources = false := by
  decide +kernel

/-- Unlawful non-startup retention is never executed and is reported, while
lawful startup-storage retention still executes. -/
theorem rtfix_rt05_unlawful_retention_blocked :
    let bad : SetupResource := ⟨8, .retained, true, false⟩
    let ok : SetupResource := ⟨9, .retained, true, true⟩
    bad.lawfulDisposition = false ∧
    (prepare (rtRefused [bad])).dispositions = [] ∧
    unaccountedOwned [bad] (prepare (rtRefused [bad])).dispositions = [bad] ∧
    (prepare (rtRefused [bad, ok])).dispositions = [⟨9, .retained, true, false, false⟩] ∧
    unaccountedOwned [bad, ok] (prepare (rtRefused [bad, ok])).dispositions = [bad] := by
  decide +kernel

/-- The group ledger carries the refused member's dispositions that the
governed `GroupOutcome` cannot hold, and a preflight refusal attempts nobody. -/
theorem rtfix_cl4c_group_ledger :
    let res : SetupResource := ⟨9, .destroyed, true, false⟩
    let sFail := rtRefused [res]
    let g : GroupCall := ⟨.locked, [⟨1, 1, 1, sFail⟩], [], 16384, setup.repository, []⟩
    let gShort : GroupCall := { g with capacity := 0 }
    (enterGroupDisposed g).2 = [(1, [⟨9, .destroyed, true, false, false⟩])] ∧
    (enterGroupDisposed gShort).1 = ⟨[], false, some .storage, none⟩ ∧
    (enterGroupDisposed gShort).2 = [] := by
  decide +kernel

end Regression

namespace AdmissionRegression

private def qos : QoS :=
  {depth := 3, reliable := true, dropOldest := false, priority := .cs4,
                   timing := none, eventOnly := true}

private def component := Source.part 41 6

private def pack := Source.package 50 4

private def supply := Source.part 30 1

private def site : UseSite :=
  {part := component, kind := .adapter, role := 4, declaredRole := some 4,
                       permitted := [4], selected := true, accounted := true}

private def endpoint : Route :=
  {routeId := 31, key := 91, requested := qos, offered := qos,
   finite := none, responseBound := none, assurance := none, assessed := none,
   ownedValues := false, budget := none, sources := [pack,supply], fact := none, contexts := [7]}

private def offered : PackageRow := {id := 50, revision := 4, authority := some .supported}

private def facts : Evidence :=
  {packages := [offered], members := some [pack,component,supply],
   graph := some [component,supply], declared := [component,supply,pack], uses := [site],
   level := some .b, asil := true, compatibility := [pack],
   compatRecords := [⟨pack,.supported,[component,supply],[7]⟩]}

private def gs := [ResourceGuarantee.recover, .cleanup]

private def sc := GuaranteeScope.helper 41

private def decl (g : ResourceGuarantee) : GuaranteeDecl :=
  {scope := sc, guarantee := g, kind := some .helperLocal, covered := some [1],
   closure := some [1,3], message := some 72, phases := some [1], contexts := some [7],
   domain := some .notApplicable, causes := some .notApplicable, state := .established,
   configuration := some pack, evidence := some component}

private def dep (g : ResourceGuarantee) := (pack,41,g)

private def make (m : Mode) : Setup :=
  {mode := m, routes := [endpoint], evidence := facts, capacity := 4096, placed := true,
   utcNs := some 0, releaseDay := 0, provider := 9, contract := pack, check := ⟨9,pack,true⟩,
   helperScopes := [41], helperPackages := [(41,pack)], helperParts := [(41,[component,pack])],
   helperContexts := [(41,[7])], contractDependencies := gs.map dep,
   packageDependencies := gs.map dep,
   guarantees := gs.map decl, reachability := gs.map fun g => ⟨sc,g,72,[1],[1,3]⟩
   operations := gs.flatMap fun g => [1,3].map fun op => ⟨pack,.supported,component,sc,g,72,op⟩}

private def path (ctx : ExecContext) : Route :=
  {endpoint with endingSources := ⟨some (some (.declared 9)),none⟩, endingContext := some (9,ctx)}

private def clean (m : Mode) := {make m with routes := [path .eligible]}

private def strict := [Mode.enforce,.locked]

private def active := Mode.report :: strict

private def allModes := Mode.off :: active

private def admits (s : Setup) := (prepare s).errors.isEmpty

private def ending := "req~ssr-strict-rule-ending-path~2"

private def seen (s : Setup) (sid : String) := (prepare s).stored.any fun x =>
  x.findings.any fun f => f.rule == sid

private def wide (m : Mode) := {make m with routes := []}

private def absent (m : Mode) := {wide m with evidence.uses := [{site with kind := .helper}]}

private def indirect (m : Mode) :=
  let deps := (gs ++ [ResourceGuarantee.release]).map dep
  {clean m with contractDependencies := deps, packageDependencies := deps}

private def noContract (m : Mode) := {clean m with contractDependencies := [dep .cleanup]}

private def faulty (m : Mode) (failure : Bool) :=
  {clean m with evidence.issues :=
    [{source := component, id := 4, revision := 1, qualifier := none, failure}]}

private def localOnly (s : Setup) := {s with evidence.uses := [], routes :=
  [{path .eligible with uses := [site], sources := [pack,supply,component]}]}

private def absentCompat (m : Mode) :=
  {absent m with evidence.compatRecords := [], evidence.level := some .qm, evidence.asil := false}

private def outside (m : Mode) :=
  {absent m with evidence.graph := some [component], evidence.outside := [supply],
                 helperParts := [(41,[pack,component,supply])]}

private def missed (m : Mode) :=
  {clean m with operations := (clean m).operations.filter fun w =>
      w.guarantee != ResourceGuarantee.cleanup || w.operation != 3}

private def competing (m : Mode) :=
  {absent m with helperPackages := [(41,pack),(41,.package 50 5)],
                 evidence.packages := [offered,{offered with revision := 5}]}

private def missingPackage (m : Mode) :=
  let e := {facts with packages := [], compatRecords := [], compatibility := [], uses := []}
  {make m with evidence := e, helperScopes := [], guarantees := []}

private def compatRule := "req~ssr-strict-rule-package-compat-missing~1"

private def releaserRule := "req~ssr-strict-rule-package-releaser-missing~1"

private def withPath (s : Setup) (ctx : ExecContext) : Setup :=
  {s with routes := s.routes.map fun rt =>
    {rt with endingSources := ⟨some (some (.declared 9)),none⟩, endingContext := some (9,ctx)}}

private def localMiss (m : Mode) :=
  {make m with evidence.uses := [], routes :=
    [{endpoint with uses := [site], sources := [pack,supply,component]}]}

private def runs (s : Setup) :=
  advance (.init 2) (.enter 2 s) == (.running s.routes,none)

private def deep := Source.part 43 12

private def ownPkg := Source.package 52 7

private def hdep (g : ResourceGuarantee) := (ownPkg,41,g)

private def release : GuaranteeDecl :=
  {decl .release with scope := .route 31, kind := some .routeScoped, evidence := some supply,
                      required := true}

private def deepSetup (m : Mode) (documented : Bool) : Setup :=
  let support : ClaimSupport :=
    {configuration := .given pack, record := .given (supply,.established)}
  let rt := {path .eligible with assurance := some .asilB, assessed := some .asilB,
                                  assuranceSupport := support}
  let ms := [pack,ownPkg,supply,component,deep]
  let e := {facts with
    members := some ms, declared := ms, graph := some [component,supply,deep],
    certificates := [⟨31,.assurance .asilB,support,[7]⟩],
    packages := [offered,{offered with id := 52, revision := 7}],
    compatibility := [pack,ownPkg],
    compatRecords := [⟨pack,.supported,[supply,component] ++
      (if documented then [deep] else []),[7]⟩,
                      ⟨ownPkg,.supported,[component,deep],[7]⟩]}
  let s := make m
  {s with
    evidence := e, routes := [rt], helperParts := [(41,[ownPkg,component,deep])],
    helperPackages := [(41,ownPkg)], contractDependencies := gs.map hdep,
    packageDependencies := gs.map hdep,
    guarantees := release :: (s.guarantees.map fun z =>
      {z with configuration := some ownPkg, evidence := some deep}),
    reachability := ⟨.route 31,.release,72,[1],[1,3]⟩ :: s.reachability,
    operations := ([1,3].map fun op => OperationEvidence.mk pack .supported supply
       (.route 31) .release 72 op) ++ s.operations.map fun w =>
         {w with configuration := ownPkg, record := deep}}

private def both (m : Mode) :=
  let ps := [pack, Source.package 50 5]
  {competing m with
    helperParts := [(41,component :: ps)], evidence.members := some (component :: supply :: ps),
    evidence.declared := component :: supply :: ps, evidence.compatibility := ps,
    evidence.compatRecords := ps.map fun p =>
      ⟨p,.supported,[component,supply] ++ ps.filter (· != p),[7]⟩}

private def finalRule := "req~ssr-strict-rule-setup-alive~3"

private def ver : ItemStatus := ⟨"r",finalRule,3,some "Adopted"⟩

private def emptyGroup : GroupCall := ⟨.locked,[],[37],100,"r",[ver]⟩

private def offGraph (m : Mode) :=
  {deepSetup m false with evidence.graph := some [component,supply], evidence.outside := [deep]}

private def missingPart (m : Mode) :=
  {deepSetup m false with evidence.members := some [pack,ownPkg,supply,component]}

private def requestedGap (m : Mode) :=
  let s := deepSetup m true
  {s with evidence.packages := s.evidence.packages.filter (·.id != 50),
          evidence.compatibility := [ownPkg],
          evidence.compatRecords := s.evidence.compatRecords.filter (·.package == ownPkg)}

private def admissionTarget (subject : Subject) (g : ResourceGuarantee) : CheckTarget :=
  ⟨subject, .admission (some 31) component g [pack]⟩

private def helperTarget := packageTarget none (sc, some (50,4))

private def routeTarget := packageTarget (some 91) (.route 31, some (50,4))

private def failed (s : Setup) (key : CheckKey) : Bool :=
  (prepare s).stored.any fun rep =>
    rep.checks.any fun c => c.key == key && c.outcome == .failed &&
      c.findings.any fun f => f.severity == .forbidden && rep.findings.contains f

private def groupRun (s : Setup) : Bool :=
  let call := {emptyGroup with
    mode := s.mode, members := [⟨31,2,2,s⟩], omitted := [], capacity := 8192}
  (enterGroup call).outcomes.any fun o => o.phase == .running s.routes

private def graphFails (s : Setup) : Bool :=
  !admits s && failed s (.setup,membershipRule) &&
    !(reportFor s).dependencies.any (·.admitted)

private def conflict (s : Setup) : Bool :=
  let alternatives := [pack, Source.package 50 5]
  !admits s && (prepare s).stored.any fun rep =>
    rep.classes == [⟨sc,some (50,4),some (50,4),.supported⟩,
                    ⟨sc,some (50,5),some (50,5),.supported⟩] &&
    rep.refusals.contains (.setup,.packageChoice 41 alternatives) &&
    !seen s "req~ssr-strict-rule-package-unoffered~1"

private def skippedPackage (s : Setup) : Bool :=
  (prepare s).stored.any fun rep =>
    seen s "req~ssr-strict-rule-package-unoffered~1" &&
    [compatRule,releaserRule].all fun rule =>
      rep.unrun.contains (routeTarget,rule) &&
        !(rep.checks.any (fun c => c.key == (routeTarget,rule)))

private def badPaths (s : Setup) : List Setup :=
  s :: [ExecContext.nativeWork,.nativeCaused,.nativeShared].map (withPath s)

private def bound (text : String) (duties : List String) (items : List ItemStatus) : Bool :=
  boundaries.length == 11 && boundaries.all fun (sid, sentence) =>
    text.contains sentence && duties.contains sid && items.any (·.sid == sid)

-- K1
private def orphan_adapterTest : Bool :=
  allModes.all fun m =>
    let s := wide m
    !runs s && !groupRun s && (setupErrors s).contains (.setup,.unboundAdapter component) &&
      (seen s ending == (m != .off)) && (reportFor s).dependencies.all (!·.admitted)

#guard orphan_adapterTest

/-- A composition without a route cannot install a selected adapter. -/
theorem orphan_adapter :
    unboundAdapter (wide .locked) = some site ∧
    (prepare (wide .off)).errors ≠ [] := by
  decide +kernel

-- K2
private def supplier_releaseTest : Bool :=
  allModes.all fun m =>
    let s := indirect m
    let idle := {s with evidence.uses := []}
    !admits s && requiredFor s sc .release && !establishedFor s sc .release &&
      !admits {s with routeDependencies := [(31,41,.release)]} &&
      admits idle && !(requiredFor idle sc .release)

#guard supplier_releaseTest

/-- An additional supplier edge is live only while its admission is selected. -/
theorem supplier_release :
    requiredFor (indirect .off) sc .release ∧
    !requiredFor {indirect .off with evidence.uses := []} sc .release := by
  decide +kernel

-- Keep the supplier pair and the QM selection fixed. Only the active claim changes.
private def claimDependency (timing assurance : Bool) : Setup :=
  let s := indirect .off
  let support : ClaimSupport := {configuration := .given pack}
  {s with
    evidence.level := some .qm, evidence.asil := false,
    routes := [{path .eligible with
      timingSupport := support, assuranceSupport := support,
      finite := if timing then some (.response 15) else none,
      assurance := if assurance then some .asilB else none}]}

#guard
  let idle := claimDependency false false
  let activeTiming := claimDependency true false
  let activeScope := claimDependency false true
  !requiredFor idle sc .release && requiredFor activeTiming sc .release &&
    requiredFor activeScope sc .release &&
    !requiredFor {activeTiming with contractDependencies := gs.map dep} sc .release &&
    !requiredFor {activeTiming with packageDependencies := gs.map dep} sc .release

/-- A timing request activates its supplier dependency even without an ASIL selection. -/
theorem timing_dependency :
    requiredFor (claimDependency true false) sc .release ∧
    ¬ requiredFor (claimDependency false false) sc .release := by
  decide +kernel

-- K3
private def absent_contractTest : Bool :=
  active.all fun m =>
    let s := noContract m
    !admits s && gapFor s sc .recover == some .contract &&
      failed s (admissionTarget .setup .recover,"req~ssr-strict-rule-assured-helper~1")

#guard absent_contractTest

/-- Recovery naming is checked independently of operation coverage. -/
theorem absent_contract :
    gapFor (noContract .report) sc .recover = some .contract ∧
    (compositionFindings (noContract .report)).any
      (·.rule == "req~ssr-strict-rule-assured-helper~1") := by
  decide +kernel

-- A missing package dependency affects route naming only without a direct declaration.
#guard active.all fun m =>
  let s := {clean m with packageDependencies := [dep .cleanup]}
  let direct := {s with routeDependencies := [(31,41,.recover)]}
  let route := "req~ssr-strict-rule-assured-helper-exhaustion-named-route~1"
  let pkg := "req~ssr-strict-rule-assured-helper-exhaustion-named-package~1"
  let both := {missed m with contractDependencies := [dep .cleanup]}
  failed s (admissionTarget (.route 31) .recover,route) &&
    failed s (admissionTarget .setup .recover,pkg) && !seen direct route &&
    failed direct (admissionTarget .setup .recover,pkg) &&
    gapFor direct sc .recover == some .package &&
    failed both (admissionTarget .setup .recover,"req~ssr-strict-rule-assured-helper~1") &&
    failed both (admissionTarget .setup .cleanup,
        "req~ssr-strict-rule-assured-helper-cleanup-evidence~2")

-- The operation numbers alone cannot cover a different execution context.
#guard active.all fun m =>
  let s := {clean m with helperContexts := [(41,[7,8])]}
  !admits s && gapFor s sc .cleanup == some .context &&
    failed s (admissionTarget .setup .cleanup,
        "req~ssr-strict-rule-assured-helper-cleanup-evidence~2")

-- K4
private def shared_issueTest : Bool :=
  strict.all fun m =>
    let ack : Ack := {source := component, id := 4, revision := 1, reference := "D",
                       approver := "P", date := "T"}
    let f := faulty m true
    let d := faulty m false
    let covered := {d with evidence.acks := [ack]}
    let excluded := {f with
      routes := [{path .eligible with fact := some 22}],
      evidence.issues := f.evidence.issues.map fun i => {i with qualifier := some 12}}
    !admits f && !admits d && !admits (localOnly f) && !admits (localOnly d) &&
      failed f (.route 31,"req~ssr-strict-known-failure-refused~1") &&
      (reportFor f).failures.map Prod.snd == [[31]] &&
      (reportFor f).failures == (reportFor (localOnly f)).failures &&
      (reportFor d).deviations == (reportFor (localOnly d)).deviations &&
      admits covered && (reportFor covered).acknowledgements.map AckRow.routes == [[31]] &&
      admits excluded && (reportFor excluded).failures.map Prod.snd == [[]]

#guard shared_issueTest

/-- Shared and local participants have identical reach and acknowledgement rules. -/
theorem shared_issue :
    (reportFor (faulty .enforce true)).failures.map Prod.snd = [[31]] ∧
    (reportFor (faulty .locked false)).deviations.map (·.2.2) = [[31]] := by
  decide +kernel

-- K5
private def qm_credentialsTest : Bool :=
  active.all fun m =>
    let s := absentCompat m
    (admits s == (m == .report)) && failed s (helperTarget,compatRule) &&
      failed {s with evidence.packages := [{offered with authority := none}]}
        (helperTarget,releaserRule)

#guard qm_credentialsTest

/-- A selected QM helper needs compatibility even with zero endpoints. -/
theorem qm_credentials :
    (compositionFindings (absentCompat .enforce)).any (·.rule == compatRule) := by
  decide +kernel

-- K6
private def observed_dependencyTest : Bool :=
  strict.all fun m =>
    let s := outside m
    graphFails s && graphFails {s with evidence.outside := []} &&
      admits {s with evidence.graph := some [component,supply], evidence.outside := []}

#guard observed_dependencyTest

/-- An observed helper dependency cannot use the outside exemption. -/
theorem observed_dependency :
    (setupTriggers .locked (observedGraph (outside .locked))).any
      (fun t => t.site.any (·.part == supply) && t.rule == membershipRule) := by
  decide +kernel

-- K7
private def absent_operationTest : Bool :=
  active.all fun m =>
    let s := missed m
    !admits s && gapFor s sc .cleanup == some (.operation 3) &&
      failed s (admissionTarget .setup .cleanup,
        "req~ssr-strict-rule-assured-helper-cleanup-evidence~2")

#guard absent_operationTest

/-- Both ordinary and strict decisions identify missing cleanup evidence. -/
theorem absent_operation :
    gapFor (missed .report) sc .cleanup = some (.operation 3) ∧
    (compositionFindings (missed .report)).any
      (·.rule == "req~ssr-strict-rule-assured-helper-cleanup-evidence~2") := by
  decide +kernel

-- K8
private def competing_selectionsTest : Bool :=
  active.all fun m => conflict (competing m)

#guard competing_selectionsTest

/-- Two disclosed revisions remain distinguishable in a conflict. -/
theorem competing_selections :
    (reportFor (competing .report)).classes.map Combination.offered =
      [some (50,4), some (50,5)] ∧ choiceConflicts (competing .report) = [41] := by
  decide +kernel

-- No selected identity is distinct from two selections and from an unoffered revision.
#guard active.all fun m =>
  let s := {absent m with helperPackages := []}
  let target := packageTarget none (sc,none)
  let key := (target,"req~ssr-strict-rule-package-unoffered~1")
  (reportFor s).classes == [⟨sc,none,none,.missing⟩] && (choiceConflicts s).isEmpty &&
    failed s (target,releaserRule) && (reportFor s).unrun.contains key &&
    (reportFor s).unrun.contains (target,compatRule) && !seen s key.2

-- K9
private def unexecuted_packageTest : Bool :=
  active.all fun m => skippedPackage (missingPackage m)

#guard unexecuted_packageTest

/-- Missing package data never yields a positive credential row. -/
theorem unexecuted_package :
    packageReady (missingPackage .report) (routeTarget,compatRule) = false ∧
    packageReady (missingPackage .report) (routeTarget,releaserRule) = false := by
  decide +kernel

-- K10
private def enforced_pathsTest : Bool :=
  strict.all fun m => [make m,localMiss m].all fun s =>
    admits (withPath s .eligible) && (reportFor s).endingPaths == [(31,.absent .unavailable)] &&
      (badPaths s).all fun bad => !admits bad && failed bad (.route 31,ending)

#guard enforced_pathsTest

/-- Both adapter placements require actual independent work. -/
theorem enforced_paths :
    endingError endpoint facts = some (.endingPath 31 91) ∧
    endingError (path .eligible) facts = none := by
  decide +kernel

-- K11
private def ordinary_pathsTest : Bool :=
  [Mode.off,.report].all fun m => [make m,localMiss m].all fun s =>
    runs (withPath s .eligible) && groupRun (withPath s .eligible) &&
    (badPaths s).all fun bad =>
      !runs bad && !groupRun bad && (setupErrors bad).contains (.route 31,.endingPath 31 91) &&
      (prepare bad).stored.isSome == (m == .report) && seen bad ending == (m == .report)

#guard ordinary_pathsTest

/-- Ordinary entry and group entry enforce the same four path exclusions. -/
theorem ordinary_paths :
    (advance (.init 2) (.enter 2 (withPath (make .off) .nativeCaused))).1 = .init 3 ∧
    (advance (.init 2) (.enter 2 (make .report))).1 = .init 3 := by
  decide +kernel

-- K12
private def deep_coverageTest : Bool :=
  allModes.all fun m =>
    let s := deepSetup m false
    let good := deepSetup m true
    !admits s && (scopeParts s (.route 31)).contains deep &&
      !establishedFor s (.route 31) .release && !(reportFor s).claims.any ClaimRow.admitted &&
      admits good && (guaranteeRow good (.route 31) .release).admitted &&
      (reportFor good).claims.any ClaimRow.admitted

#guard deep_coverageTest

/-- A helper's own package cannot substitute for route-wide coverage. -/
theorem deep_coverage :
    establishedFor (deepSetup .locked false) (.route 31) .release = false ∧
    establishedFor (deepSetup .locked true) (.route 31) .release = true := by
  decide +kernel

-- K13
private def installed_conflictTest : Bool :=
  active.all fun m =>
    let s := both m
    conflict s && admits {s with helperPackages := [(41,pack)]} &&
      [pack, Source.package 50 5].all fun p => packageCompatCovered s.evidence p [component] [7]

#guard installed_conflictTest

/-- Two independently witnessed packages still require a single choice. -/
theorem installed_conflict :
    choiceConflicts (both .locked) = [41] ∧
    (reportFor (both .locked)).classes.map Combination.authority = [.supported,.supported] := by
  decide +kernel

-- K14
private def asil_credentialsTest : Bool :=
  active.all fun m =>
    let s := {absent m with evidence.compatRecords := []}
    !admits s && gapFor s sc .cleanup == some .compatibility && failed s (helperTarget,compatRule)

#guard asil_credentialsTest

/-- Missing compatibility yields ordinary and policy diagnostics together. -/
theorem asil_credentials :
    let s := {absent .report with evidence.compatRecords := []}
    gapFor s sc .cleanup = some .compatibility ∧
      (compositionFindings s).any (·.rule == compatRule) := by
  decide +kernel

-- K15
private def graph_contradictionTest : Bool :=
  strict.all fun m =>
    let s := offGraph m
    graphFails s && graphFails {s with evidence.outside := []} &&
      graphFails {deepSetup m true with
        evidence.graph := some [component,supply],
        evidence.outside := [deep]} && !(reportFor s).claims.any ClaimRow.admitted

#guard graph_contradictionTest

/-- A real reached operation defeats an outside claim on its revision. -/
theorem graph_contradiction :
    (setupTriggers .enforce (observedGraph (offGraph .enforce))).any
      (fun t => t.site.any (·.part == deep) && t.rule == membershipRule) := by
  decide +kernel

-- K16
private def absent_build_partTest : Bool :=
  allModes.all fun m =>
    let s := missingPart m
    !admits s && !installedIn s sc deep && !establishedFor s sc .cleanup &&
      !establishedFor s (.route 31) .release &&
      !establishedFor {deepSetup m true with evidence.members := s.evidence.members}
        (.route 31) .release

#guard absent_build_partTest

/-- Neither scope establishes a guarantee on an absent build revision. -/
theorem absent_build_part :
    establishedFor (missingPart .off) sc .cleanup = false ∧
    establishedFor (missingPart .off) (.route 31) .release = false := by
  decide +kernel

-- K17
private def requested_packageTest : Bool :=
  active.all fun m =>
    let s := requestedGap m
    !admits s && skippedPackage s && (reportFor s).claims.all (!·.admitted)

#guard requested_packageTest

/-- An explicit claim cannot turn a skipped prerequisite into a pass. -/
theorem requested_package :
    executed (requestedGap .enforce) (routeTarget,releaserRule) = false ∧
    executed (requestedGap .enforce) (routeTarget,compatRule) = false := by
  decide +kernel

-- K18
private def report_limitsTest : Bool :=
  active.all fun m =>
    let g := {emptyGroup with mode := m}
    let cap := requiredGroupCapacity g
    (prepare (clean m)).stored.any (fun r => bound r.observation r.duties r.items) &&
    (enterGroup {g with capacity := cap - 1}).preflight == some .storage &&
    (enterGroup {g with capacity := cap}).report.any fun r =>
      groupRows r + (if m == .report then 1 else 0) == cap && bound r.observation r.duties r.items

#guard report_limitsTest

/-- Every single and omitted-only group report includes all eleven boundaries. -/
theorem report_limits :
    (reportFor (clean .report)).duties.length = 14 ∧
    (enterGroup emptyGroup).report.any (fun r => r.items.length == 15) := by
  decide +kernel

-- Remove just the last statement. The named-check sentence and all citations remain.
#guard
  let text := (observationLimits.dropEnd boundaries.getLast!.2.length).toString
  text.contains "Only predicates of named checks" &&
    boundaries.dropLast.all (fun row => text.contains row.2) &&
    !text.contains boundaries.getLast!.2 && text != observationLimits

private def observed : UseSite := {site with selected := false, runtime := true}

private def undeclaredUse (m : Mode) (localUse : Bool) : Setup :=
  if localUse then
    {localMiss m with routes :=
      [{endpoint with uses := [observed], sources := [pack,supply,component]}]}
  else {make m with evidence.uses := [observed]}

private def qmUse (m : Mode) (localUse : Bool) : Setup :=
  {undeclaredUse m localUse with evidence.asil := false, evidence.level := some .qm}

private def blocksMissingPath (s : Setup) : Bool :=
  !runs s && !groupRun s && (buildsFor s).any (·.error == some (.endingPath 31 91)) &&
    (reportFor s).endingPaths == [(31,.absent .unavailable)] &&
    (seen s ending == (s.mode != .off)) &&
    (s.mode == .off || failed s (.route 31,ending))

private def asilWork : Bool :=
  allModes.all fun m => [false,true].all fun loc =>
    let s := undeclaredUse m loc
    blocksMissingPath s && (seen s membershipRule == (m != .off)) &&
      (participants s).contains (some 31,component) && (helperSelections s).isEmpty

#guard asilWork

/-- U1. Both placements require the path even when ASIL selection was omitted. -/
theorem observed_asil_path : asilWork = true := by decide +kernel

private def qmWork : Bool :=
  allModes.all fun m => [false,true].all fun loc =>
    let s := qmUse m loc
    let ok := withPath s .eligible
    blocksMissingPath s && runs ok && groupRun ok &&
      !runs (withPath s .nativeCaused) &&
      (reportFor ok).endingPaths == [(31,.given (.declared 9))]

#guard qmWork

/-- U2. Removing the process and transport ASIL flags cannot bypass ordinary entry. -/
theorem observed_qm_path : qmWork = true := by decide +kernel

private def orphanWork : Bool :=
  allModes.all fun m =>
    let s := {qmUse m false with routes := []}
    let idle := {s with evidence.uses := []}
    !runs s && !groupRun s && unboundAdapter s == some observed &&
      (prepare s).errors.contains (.setup,.unboundAdapter component) &&
      (seen s ending == (m != .off)) && (reportFor s).endingPaths.isEmpty &&
      runs idle && groupRun idle && (participants idle).isEmpty

#guard orphanWork

/-- U5. An observed orphan blocks entry. Its passive disclosure alone does not. -/
theorem observed_orphan : orphanWork = true := by decide +kernel

private def uncoveredUse (m : Mode) : Setup :=
  {missingPart m with
    evidence.uses := [observed],
    evidence.issues := [{source := deep, id := 24, revision := 1, qualifier := none,
                         failure := true}]}

private def uncoveredWork : Bool :=
  allModes.all fun m =>
    let s := uncoveredUse m
    let r := reportFor s
    !runs s && !groupRun s && (scopeParts s (.route 31)).contains deep &&
      gapFor s (.route 31) .release == some (.component deep) &&
      !establishedFor s (.route 31) .release && !(guaranteeRow s (.route 31) .release).admitted &&
      !r.claims.isEmpty && r.claims.all (!·.admitted) && r.failures.map Prod.snd == [[31]] &&
      (buildsFor s).any (·.error == some (.unestablished .assurance .unsupported))

#guard uncoveredWork

/-- U3. Missing revision 43@12 defeats both evidence gates and remains in issue reach. -/
theorem observed_component : uncoveredWork = true := by decide +kernel

private def qmHidden (m : Mode) (fault : Bool) (explicit : Bool) : Setup :=
  {offGraph m with
    routes := [path .eligible], evidence.asil := false, evidence.level := some .qm,
    evidence.uses := [{observed with selected := explicit}],
    evidence.issues := [{source := deep, id := 24, revision := 1, qualifier := none,
                         failure := fault}]}

private def hiddenWork : Bool :=
  strict.all fun m => [true,false].all fun fault =>
    let s := qmHidden m fault false
    let control := qmHidden m fault true
    let r := reportFor s
    !runs s && !groupRun s && !runs control && (scopeParts s (.route 31)).contains deep &&
      scopeParts s (.route 31) == scopeParts control (.route 31) &&
      !establishedFor s (.route 31) .release && !(guaranteeRow s (.route 31) .release).admitted &&
      failed s (.setup,membershipRule) &&
      (if fault then r.failures.map Prod.snd == [[31]] &&
        seen s "req~ssr-strict-known-failure-refused~1"
       else r.deviations.map (·.2.2) == [[31]] && seen s "req~ssr-strict-deviation-refused~2")

#guard hiddenWork

/-- U4. An outside label cannot hide an observed dependency, failure or deviation. -/
theorem observed_issue_reach : hiddenWork = true := by decide +kernel

-- Keep all component records fixed and add one runnable context at the observed role.
#guard
  let s := {deepSetup .off true with evidence.uses := [observed]}
  let extra := {s with helperContexts := [(41,[7,8])]}
  runs s && !runs extra && scopeContexts extra (.route 31) == [7,8] &&
    gapFor extra (.route 31) .release == some .context

private def second : UseSite := {site with part := .part 42 6, kind := .helper}

private def mixedTasks (m : Mode) (bad : Bool) : Setup :=
  let s := if bad then missed m else clean m
  {s with
    evidence.uses := [site,second], helperScopes := [41,42],
    evidence.graph := some [component,supply,second.part],
    evidence.members := some [pack,supply,component,second.part],
    evidence.declared := [pack,supply,component,second.part],
    evidence.compatRecords := [⟨pack,.supported,[component,supply,second.part],[7]⟩],
    helperContexts := [(41,[7]),(42,[7])],
    helperParts := [(41,[component,pack]),(42,[second.part])]}

private def cleanupRule := "req~ssr-strict-rule-assured-helper-cleanup-evidence~2"

private def firstKey : CheckKey := (admissionTarget .setup .cleanup,cleanupRule)

private def secondKey : CheckKey :=
  (⟨.setup,.admission (some 31) second.part .cleanup []⟩,cleanupRule)

private def mixedLedger (bad : Bool) : Bool :=
  active.all fun m =>
    let s := mixedTasks m bad
    let tasks := (admissionPlan s).filter (·.1.2 == cleanupRule)
    tasks.map Prod.fst == [firstKey,secondKey] &&
      tasks.map (fun t => (t.2.1 (), (runAdmission t).isSome)) == [(true,bad),(false,false)] &&
      establishedFor s sc .cleanup == !bad &&
      (prepare s).stored.any fun r =>
        r.unrun.contains secondKey && !r.unrun.contains firstKey &&
        !(r.checks.any (·.key == secondKey)) &&
        (if bad then failed s firstKey else r.checks.contains ⟨firstKey,.passed,[]⟩) &&
        r.checks.contains ⟨(helperTarget,compatRule),.passed,[]⟩ &&
        r.unrun.contains (packageTarget none (.helper 42,none),compatRule) &&
        rows r ≤ requiredCapacity s

#guard mixedLedger false

#guard mixedLedger true

/-- M1. Helper 41 ran cleanly, even while helper 42 lacked prerequisites. -/
theorem clean_and_skipped : mixedLedger false = true := by decide +kernel

/-- M2. Failure of helper 41 cannot conceal the separate skip for helper 42. -/
theorem failed_and_skipped : mixedLedger true = true := by decide +kernel

/-- Deleting either invocation independently violates completeness for both mixed runs. -/
theorem mixed_deletion (bad : Bool) (r : Report)
    (valid : ReportObligation (mixedTasks .report bad) r) :
    firstKey ∈ r.checks.map CheckRow.key ∧ secondKey ∈ r.unrun := by
  constructor
  · apply Classical.byContradiction
    intro h
    exact erased_check_fails (mixedTasks .report bad) r firstKey
      (by cases bad <;> decide +kernel) h valid
  · apply Classical.byContradiction
    intro h
    exact erased_skip_fails (mixedTasks .report bad) r secondKey
      (by cases bad <;> decide +kernel) h valid

private def crossed := {site with role := 5, permitted := [4,5], runtime := true}

private def wrongSlot (m : Mode) := {clean m with evidence.uses := [crossed]}

private def wrongBinding : Bool :=
  active.all fun m =>
    let s := wrongSlot m
    let key : CheckKey := (⟨.setup,.binding crossed⟩,adapterRoleRule)
    (prepare s).errors.contains (.setup,.unboundAdapter component) &&
      failed s key && (prepare s).stored.any fun r =>
        (plannedKeys s).contains key && !r.unrun.contains key &&
        r.items.any (·.sid == adapterRoleRule) &&
        r.findings.any fun f =>
          f.subject == .setup && f.site == some crossed && f.rule == adapterRoleRule &&
          f.severity == .forbidden && (r.refusals.contains (.setup,.policy f) == (m != .report))

#guard wrongBinding

/-- X1. Two permitted roles can still be incorrectly paired. Report remains advisory. -/
theorem cross_role_finding : wrongBinding = true := by decide +kernel

#guard active.all fun m =>
  let s := {localOnly (clean m) with routes :=
    [{path .eligible with uses := [crossed], sources := [pack,supply,component]}]}
  failed s (⟨.route 31,.binding crossed⟩,adapterRoleRule) &&
    (prepare s).errors.contains (.setup,.unboundAdapter component)

private def noCitation (m : Mode) : Setup :=
  let s := deepSetup m true
  {s with routes := s.routes.map fun r => {r with sources := [supply]}}

private def unofferedRule := "req~ssr-strict-rule-package-unoffered~1"

private def citationLedger : Bool :=
  active.all fun m =>
    let s := noCitation m
    let r := s.resolve (s.routes.headD endpoint)
    certified r s.evidence .assurance r.assuranceSupport pack supply &&
      r.assuranceSupport.missing r .assurance s.evidence == some (.uninstalled pack) &&
      !runs s && !seen s unofferedRule && (prepare s).stored.any fun rep =>
        rep.classes == (reportFor (deepSetup m true)).classes &&
        rep.classes.contains ⟨.route 31,some (50,4),some (50,4),.supported⟩ &&
        rep.checks.contains ⟨(routeTarget,unofferedRule),.passed,[]⟩ &&
        rep.checks.contains ⟨(routeTarget,compatRule),.passed,[]⟩ &&
        rep.refusals.contains (.route 31,.unestablished .assurance (.uninstalled pack))

#guard citationLedger

/-- Q1. A broken citation is an ordinary source error, while the active offer remains visible. -/
theorem missing_citation : citationLedger = true := by decide +kernel

-- A different citation must preserve both requests. Only the unoffered one is a gap.
#guard active.all fun m =>
  let s := noCitation m
  let alt := Source.package 50 5
  let t := {s with routes := s.routes.map fun r => {r with sources := [alt,supply]}}
  let k := packageTarget (some 91) (.route 31,some (50,5))
  let rep := reportFor t
  rep.classes.contains ⟨.route 31,some (50,5),none,.gap⟩ &&
    rep.classes.contains ⟨.route 31,some (50,4),some (50,4),.supported⟩ &&
    failed t (k,unofferedRule) && rep.unrun.contains (k,compatRule) &&
    rep.checks.contains ⟨(routeTarget,unofferedRule),.passed,[]⟩

private def lacking := {site with declaredRole := none, runtime := true}

private def declaration := "req~ssr-strict-rule-adapter-declaration~1"

private def roleKey (sub : Subject) (u : UseSite) : CheckKey :=
  (⟨sub,.binding u⟩,adapterRoleRule)

private def roleCase (m : Mode) (localUse process : Bool) (u : UseSite) : Setup :=
  let s := deepSetup m true
  {s with
    evidence.asil := process, evidence.uses := if localUse then [] else [u]
    routes := s.routes.map fun r =>
      {r with uses := if localUse then [u] else []
              sources := if localUse then [pack,supply,component] else r.sources}}

private def missingDeclaration (s : Setup) (sub : Subject) : Bool :=
  let k := roleKey sub lacking
  let advisory := s.mode == .report
  runs s == advisory && groupRun s == advisory &&
    failed s (⟨sub,.whole⟩,declaration) && (prepare s).stored.any fun p =>
      p.unrun.contains k && !(p.checks.map CheckRow.key).contains k &&
      p.findings.any fun f => f.subject == sub && f.site == some lacking &&
        f.rule == declaration && (p.refusals.contains (sub,.policy f) == !advisory)

private def assuredRoles (localUse : Bool) : Bool :=
  active.all fun m => [false,true].all fun process =>
    let s := roleCase m localUse process lacking
    let sub := if localUse then Subject.route 31 else .setup
    s.routes.map Route.assurance == [some .asilB] &&
      helperSelections s == [(some 31,component)] && missingDeclaration s sub &&
      (reportFor s).claims.map ClaimRow.admitted == [m == .report]

/-- R4_asil. Both placements enforce ES3 independently of the process flag.
Report names the missing role and skipped ES4 without introducing a refusal. -/
theorem asil_role_required : assuredRoles false = true ∧ assuredRoles true = true := by
  constructor <;> decide +kernel

/-- R4_unknown and R4_process. The B transport alone suffices at setup. -/
theorem transport_role_required : (active.all fun m => [true,false].all fun process =>
    missingDeclaration {clean m with evidence.uses := [lacking], evidence.asil := process}
      .setup) = true := by decide +kernel

/-- R4_rolePair. One site's declaration cannot give a second site binding credit. -/
theorem mixed_roles : (active.all fun m =>
    let s := {clean m with evidence.uses := [site,lacking]}
    let p := reportFor s
    missingDeclaration s .setup && p.checks.contains ⟨roleKey .setup site,.passed,[]⟩ &&
      (p.checks.filter (·.key.2 == adapterRoleRule)).length == 1 &&
      (p.findings.filter (·.rule == declaration)).map Finding.site == [some lacking])
    = true := by decide +kernel

-- Contradictory classification cannot conceal an explicit claim. Ordinary QM stays outside ES3.
#guard active.all fun m => [true,false].all fun loc =>
  let s := roleCase m loc false lacking
  let t := {s with evidence.level := some .qm}
  let qm := {clean m with evidence.asil := false, evidence.level := some .qm,
                          evidence.uses := [lacking]}
  let sub := if loc then Subject.route 31 else .setup
  seen t declaration && (reportFor t).unrun.contains (roleKey sub lacking) &&
    !seen qm declaration && !(plannedKeys qm).contains (roleKey .setup lacking)

-- A permitted declared role runs. Even without a declaration, an impossible slot fails.
#guard active.all fun m => [true,false].all fun loc =>
  let sub := if loc then Subject.route 31 else .setup
  let ok := roleCase m loc false {lacking with declaredRole := some 4}
  let outside := {lacking with role := 7}
  let bad := roleCase m loc false outside
  runs ok && groupRun ok && seen bad declaration && failed bad (roleKey sub outside) &&
    !(reportFor bad).unrun.contains (roleKey sub outside)

private def issue50 (fault : Bool) : Issue :=
  {source := pack, id := 27, revision := 3, qualifier := none, failure := fault}

private def issueCheck (s : Setup) (fault : Bool) : Bool :=
  let i := issue50 fault
  let f := finding 31 [] i
  let k : CheckKey := (.route 31,f.rule)
  let r := s.resolve (s.routes.headD endpoint)
  certified r s.evidence .assurance r.assuranceSupport pack supply &&
    (prepare s).stored.any fun p =>
      p.classes.contains ⟨.route 31,some (50,4),some (50,4),.supported⟩ &&
      p.checks.contains ⟨(routeTarget,compatRule),.passed,[]⟩ &&
      p.records == [i] && p.findings.contains f && p.checks.contains ⟨k,.failed,[f]⟩ &&
      (p.refusals.contains (.route 31,.policy f) == (s.mode != .report)) &&
      (if fault then p.failures == [(i,[31])] else p.deviations == [(i,false,[31])])

private def citationIndependent (fault : Bool) : Bool :=
  active.all fun m =>
    let cited := {deepSetup m true with evidence.issues := [issue50 fault]}
    let uncited := {noCitation m with evidence.issues := [issue50 fault]}
    uncited.evidence == cited.evidence && !runs uncited && !groupRun uncited &&
      (prepare uncited).errors.contains (.route 31,.unestablished .assurance (.uninstalled pack)) &&
      issueCheck uncited fault && issueCheck cited fault

/-- R4_failure. Losing the citation cannot clear the failure on certified package 50@4. -/
theorem uncited_failure : citationIndependent true = true := by decide +kernel

/-- R4_deviation. The same route still reaches the unacknowledged deviation. -/
theorem uncited_deviation : citationIndependent false = true := by decide +kernel

-- A current acknowledgement changes the severity but preserves exact reach and source refusal.
#guard active.all fun m =>
  let a : Ack := ⟨pack,27,3,"decision","owner","2026-12-14",none,none⟩
  let i := issue50 false
  let s := {noCitation m with evidence.issues := [i], evidence.acks := [a]}
  let p := reportFor s
  p.acknowledgements.map AckRow.routes == [[31]] && p.deviations == [(i,true,[31])] &&
    p.findings.any (fun f => f.issue == some i && f.severity == .warning) &&
    p.refusals.contains (.route 31,.unestablished .assurance (.uninstalled pack))

-- Timing alone activates the exact revision. No inactive support, different revision or
-- established exclusion may join the affected list. Unknown facts cannot exclude.
#guard
  let i := {issue50 true with qualifier := some 2}
  let idle := {endpoint with sources := [supply], timingSupport.configuration := .given pack}
  let r := {idle with finite := some (.response 5)}
  let alt := {r with timingSupport.configuration := .given (.package 50 5)}
  let e := {facts with uses := [], issues := [i]}
  failureRows [idle,alt,{r with fact := some 1}] e == [(i,[])] &&
    failureRows [r,{r with routeId := 32, fact := some 2}] e == [(i,[31,32])]

private def shared (m : Mode) (u : UseSite) (rid : Nat := 31) : Setup :=
  let s := deepSetup m true
  let r := s.routes.headD endpoint
  let peer := {r with key := 92, routeId := rid, assurance := none, assessed := none,
                      assuranceSupport := {}, uses := [u], sources := [pack,supply,component]}
  {s with routes := [r,peer], evidence.asil := false, evidence.level := some .qm,
          evidence.processCertificates := s.evidence.certificates, evidence.uses := []}

private def orders (s : Setup) : List Setup := [s, {s with routes := s.routes.reverse}]

/-- Either endpoint order requires the peer's declaration. The missing comparison
is scheduled and skipped, and only Report admits the claim. -/
theorem shared_declaration : (active.all fun m =>
    (orders (shared m lacking)).all fun s =>
      normalized s.routes && missingDeclaration s (.route 31) &&
        (plannedKeys s).contains (roleKey (.route 31) lacking) &&
        admittedAssurance s 31 == (m == .report) &&
        (reportFor s).scopes.all fun row => row.unassessed == (m != .report))
    = true := by decide +kernel

/-- A crossed role fails the runnable comparison. A correct role passes. An unrelated QM
route needs neither this binding nor an assured helper admission. -/
theorem shared_role_controls : (active.all fun m =>
    let good := {lacking with declaredRole := some 4}
    ((orders (shared m good)).all fun s =>
      runs s && groupRun s && (reportFor s).checks.contains
        ⟨roleKey (.route 31) good,.passed,[]⟩) &&
    ((orders (shared m crossed)).all fun s =>
      let k := roleKey (.route 31) crossed
      !runs s && !groupRun s && !seen s declaration && failed s k &&
        !(reportFor s).unrun.contains k) &&
    (orders (shared m lacking 32)).all fun s =>
      runs s && groupRun s && admittedAssurance s 31 && !seen s declaration &&
        !(plannedKeys s).contains (roleKey (.route 32) lacking) &&
        (helperSelections s).isEmpty)
    = true := by decide +kernel

private def recordRoute (timed cited : Bool) : Route :=
  let proof : ClaimSupport :=
    {configuration := .given ownPkg, record := .given (pack,.established),
     phases := .given [1], reset := .given .notApplicable, faults := .given [2]}
  let r := {endpoint with sources := [ownPkg,supply] ++ (if cited then [pack] else [])}
  if timed then
    {r with finite := some (.response 7), responseBound := some 6, timingSupport := proof}
  else
    {r with assurance := some .asilB, assessed := some .asilB, assuranceSupport := proof}

private def supplier (m : Mode) (timed cited : Bool) (issues : List Issue) : Setup :=
  let r := recordRoute timed cited
  let ms := [ownPkg,pack,supply]
  let evidence : Evidence :=
    {asil := true, level := some .b, graph := some [supply], members := some ms, declared := ms,
     issues, packages := [offered,{offered with id := 52, revision := 7}],
     compatibility := [pack,ownPkg],
     compatRecords := [⟨ownPkg,.supported,[supply,pack],[7]⟩,
                       ⟨pack,.supported,[supply,ownPkg],[7]⟩],
     certificates := if timed then [⟨31,.timing (.response 7),r.timingSupport,[7]⟩]
                     else [⟨31,.assurance .asilB,r.assuranceSupport,[7]⟩]}
  {mode := m, routes := [r], evidence, capacity := 4096, placed := true,
   utcNs := some 0, releaseDay := 0, provider := 9, contract := supply, check := ⟨9,supply,true⟩}

private def recordCheck (timed : Bool) : Bool :=
  active.all fun m =>
    let ok := supplier m timed true []
    let kind := if timed then ClaimKind.timing else .assurance
    let r := recordRoute timed false
    let proof := if timed then r.timingSupport else r.assuranceSupport
    runs ok && groupRun ok && [true,false].all fun fault =>
      let i := issue50 fault
      let s := supplier m timed false [i]
      let f := finding 31 [] i
      certified (s.resolve r) s.evidence kind proof ownPkg pack && !runs s && !groupRun s &&
        (prepare s).errors.contains (.route 31,.unestablished kind (.stale pack)) &&
        [s,supplier m timed true [i]].all fun t =>
          (prepare t).stored.any fun p =>
            p.checks.contains ⟨(.route 31,f.rule),.failed,[f]⟩ &&
            p.refusals.contains (.route 31,.policy f) == (m != .report) &&
            (if fault then p.failures == [(i,[31])] else p.deviations == [(i,false,[31])])

/-- A certified record on 50@4 is an independent dependency of configuration 52@7
for both response time and ASIL-B. Losing the citation still gives the ordinary stale error. -/
theorem distinct_supplier : recordCheck true = true ∧ recordCheck false = true := by
  constructor <;> decide +kernel

/-- Acknowledgement changes severity, never reach. Only a known mismatch excludes the route. -/
theorem supplier_scope : ([true,false].all fun timed =>
    let i := {issue50 false with qualifier := some 7}
    let ack : Ack := ⟨pack,27,3,"decision","owner","2026-12-14",none,none⟩
    let r := recordRoute timed false
    let idle := {r with finite := none, assurance := none}
    !reached idle i && !reached r {i with source := .package 50 5} &&
      !reached {r with fact := some 8} i && reached {r with fact := some 7} i &&
      active.all fun m =>
        let s := {supplier m timed false [i] with evidence.acks := [ack]}
        (prepare s).stored.any fun p =>
          p.acknowledgements.map AckRow.routes == [[31]] &&
          p.deviations == [(i,true,[31])] &&
          p.findings.any fun f => f.issue == some i && f.severity == .warning)
    = true := by decide +kernel

private def namedGap (s : Setup) (g : ResourceGuarantee) (gap : GuaranteeGap) : Bool :=
  let err := (Subject.setup,Cause.guarantee sc g gap)
  let call := {emptyGroup with
    mode := s.mode, members := [⟨31,2,2,s⟩], omitted := [], capacity := 8192}
  let result := enterGroup call
  (helperSelections s).contains (some 31,component) && (admissionPlan s).length == 8 &&
    requiredFor s sc g && !establishedFor s sc g && (prepare s).errors.contains err &&
    (advance (.init 2) (.enter 2 s)).1 == .init 3 && !result.success &&
    result.outcomes.any fun o => o.attempted && o.phase == .init 3 && o.errors.contains err

private def omissions (u : UseSite) : Bool :=
  allModes.all fun m =>
    (orders {shared m u with evidence.asil := true}).all fun s =>
      runs s && groupRun s && gs.all fun g =>
        let missing := s.guarantees.filter fun d => d.scope != sc || d.guarantee != g
        namedGap {s with guarantees := missing} g .omitted

/-- For either endpoint order both entry paths name helper 41, each omitted guarantee
and its cause in every mode, even with a QM transport and only one requesting endpoint. -/
theorem shared_omissions :
    omissions {site with runtime := true} = true ∧
    omissions {site with kind := .helper} = true := by
  constructor <;> decide +kernel

/-- Direct route naming does not replace package or contract evidence. Operation 3 needs
its own binding. Scheduled work without selection does not create an assured admission. -/
theorem shared_credentials : (allModes.all fun m =>
    let s := shared m site
    let scheduled := shared m {site with runtime := true, selected := false}
    (participants scheduled).contains (some 31,component) &&
      (helperSelections scheduled).isEmpty && (admissionPlan scheduled).isEmpty &&
      gs.all fun g =>
        let rest := (gs.erase g).map hdep
        let ops := s.operations.filter fun w =>
          w.scope != sc || w.guarantee != g || w.operation != 3
        namedGap {s with contractDependencies := rest} g .contract &&
          namedGap {s with routeDependencies := [(31,41,g)], packageDependencies := rest}
            g .package &&
          namedGap {s with operations := ops} g (.operation 3))
    = true := by decide +kernel

private def placedUse (s : Setup) (u : UseSite) (atSetup : Bool) : Setup :=
  if atSetup then {s with evidence.uses := [u], routes := s.routes.map fun r =>
    {r with uses := []}}
  else s

private def useGap (u : UseSite) (atSetup : Bool) : Bool :=
  active.all fun m =>
    let base := placedUse (shared m u) u atSetup
    let target := if atSetup then CheckTarget.setup else .route 31
    (orders {base with evidence.processCertificates := []}).all fun s =>
      failed s (target,useRule) && seen s membershipRule &&
        (reportFor s).checks.contains ⟨(target,membershipRule),.passed,[]⟩ &&
        (participants s).contains (some 31,component) &&
        (helperSelections s).contains (some 31,component) == u.selected &&
        runs s == (m == .report) && groupRun s == (m == .report)

/-- The direct use fails independently of the clean inventory comparison.
Scheduling without authorization cannot create a helper selection. -/
theorem peer_use_failures :
    useGap observed false ∧ useGap observed true ∧
    useGap {site with accounted := false, runtime := true} false ∧
    useGap {site with accounted := false, runtime := true} true ∧
    useGap {site with kind := .helper, accounted := false} false ∧
    useGap {site with kind := .helper, accounted := false} true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- A single graph finding must defeat both direct-use credit and a membership pass
when the same revision is also absent from the physical build. -/
theorem peer_combined_failure : (active.all fun m => [false,true].all fun atSetup =>
    let t := placedUse (shared m observed) observed atSetup
    let s := {t with evidence.members := t.evidence.members.map (·.erase component)}
    let target := if atSetup then CheckTarget.setup else .route 31
    failed s (target,useRule) && failed s (target,membershipRule) &&
      (prepare s).errors.contains (.route 31,.unestablished .assurance .unsupported))
    = true := by decide +kernel

private def unwind := "req~ssr-strict-rule-unwinding~1"

private def missingGraph := "req~ssr-strict-declared-graph-finding-missing-graph-asil~1"

private def coexist := "req~ssr-strict-report-warnings~1"

private def processFault (unwinding : Bool) : Bool :=
  active.all fun m =>
    let t := shared m site
    let key := if unwinding then unwind else missingGraph
    let bad := {t with evidence.unwinding := unwinding,
                       evidence.graph := if unwinding then t.evidence.graph else none}
    (orders bad).all fun s =>
      !s.evidence.asil && s.processAsil && (plannedKeys s).contains (.setup,key) &&
        failed s (.setup,key) && !(reportFor s).unrun.contains (.setup,key) &&
        runs s == (m == .report) && groupRun s == (m == .report) &&
        processUnassessed s == (m != .report) &&
        (reportFor s).unrun.contains (.setup,membershipRule) == !unwinding

/-- A process certificate activates both checks before the decision. Locked
also records its independent graph rule. A route alone cannot activate unwinding. -/
theorem process_faults : processFault true ∧ processFault false ∧
    (active.all fun m =>
      let s := shared m site
      let route := {s with evidence.processCertificates := [], evidence.unwinding := true}
      let p := reportFor s
      let k := (CheckTarget.transport,coexist)
      runs s && groupRun s && !p.processUnassessed && p.coexistence == some true &&
        p.checks.any (fun c => c.key == k && c.outcome == .failed &&
          c.findings.any fun f => f.rule == coexist && f.severity == .warning) &&
        !route.processAsil && runs route && groupRun route && processUnassessed route &&
        !seen route unwind && !seen route coexist && (reportFor route).coexistence.isNone &&
        (m != .locked || failed {s with evidence.graph := none}
          (.setup,"req~ssr-strict-declared-graph-finding-missing-decl~1"))) = true := by
  constructor
  · decide +kernel
  constructor <;> decide +kernel

private def unsupported (s : Setup) : Bool :=
  !runs s && !groupRun s && !admittedAssurance s 31 && processUnassessed s &&
    (prepare s).errors.contains (.route 31,.unestablished .assurance .unsupported) &&
    (reportFor s).scopes.all ScopeRow.unassessed

private def peerWork (m : Mode) (timed : Bool) (contexts : List Nat) : Setup :=
  let s := supplier m timed true []
  let p := {endpoint with key := 92, sources := [supply], contexts}
  {s with
    routes := s.routes ++ [p]
    evidence.compatRecords := s.evidence.compatRecords.map fun c => {c with contexts := [7,8]}}

/-- Two disjoint certificates cannot be combined. An empty peer context
cannot borrow the requesting endpoint's context. Timing stays local to that endpoint. -/
theorem peer_contexts : (allModes.all fun m =>
    let s := peerWork m false [8]
    let t := peerWork m true [8]
    let separate := {s with routes := s.routes.map fun r =>
      if r.key == 92 then {r with routeId := 32} else r}
    let split := {s with evidence.certificates := s.evidence.certificates ++
      s.evidence.certificates.map fun w => {w with contexts := [8]}}
    let fixed := {s with evidence.certificates :=
      s.evidence.certificates.map fun w => {w with contexts := [7,8]}}
    (orders split).all unsupported && unsupported (peerWork m false []) &&
      [t,separate,fixed].all fun z => runs z && groupRun z) = true := by decide +kernel

/-- Installed membership and compatibility are independent. Only the claimed
package gets the wider comparison. Its failed check keeps the requesting endpoint key. -/
theorem peer_components : (allModes.all fun m =>
    let s := peerWork m false [7]
    let unlinked := {s with
      routes := s.routes.map fun r =>
        if r.key == 92 then {r with sources := [supply,component]} else r
      evidence.graph := some [component,supply]
      evidence.declared := component :: s.evidence.declared
      evidence.compatRecords := s.evidence.compatRecords.map fun c =>
        {c with components := component :: c.components}}
    let installed := some (component :: s.evidence.declared)
    let good := {unlinked with evidence.members := installed}
    let bad := {good with evidence.compatRecords := s.evidence.compatRecords}
    let key := (packageTarget (some 91) (.route 31, some (52,7)),compatRule)
    runs good && groupRun good && (orders unlinked).all unsupported &&
      (orders bad).all fun z => unsupported z && (m == .off || failed z key))
    = true := by decide +kernel

/-- Only the selected helper or adapter contributes context 8. Both guarantees are
established, but changing the placement cannot rescue an incomplete route certificate. -/
theorem peer_helper_contexts : (allModes.all fun m =>
    [{site with runtime := true},{site with kind := .helper}].all fun u =>
      let s := shared m u
      let t := {s with
        helperContexts := [(41,[8])]
        guarantees := s.guarantees.map fun d => {d with contexts := some [7,8]}
        evidence.compatRecords := s.evidence.compatRecords.map fun c => {c with contexts := [7,8]}}
      let certs := t.evidence.certificates.map fun w => {w with contexts := [7,8]}
      let ok := {t with evidence.certificates := certs, evidence.processCertificates := certs}
      runs ok && groupRun ok && !processUnassessed ok && gs.all (establishedFor t sc) &&
        (orders t).all unsupported && unsupported (placedUse t u true)) = true := by decide +kernel

private def componentSetup (m : Mode) (derived : Bool) : Setup :=
  let part : UseSite := {part := component, kind := .component, role := 0}
  let r := {endpoint with dependencies := if derived then [component] else []}
  let e := {facts with uses := if derived then [] else [part], asil := false, level := some .qm}
  {mode := m, routes := [r], evidence := e, capacity := 4096, placed := true,
   utcNs := some 0, releaseDay := 0, provider := 9, contract := supply, check := ⟨9,supply,true⟩}

private def cleanUse (p : Report) : Bool :=
  let key : CheckKey := (.setup, useRule)
  (p.checks.filter (·.key == key)) == [⟨key,.passed,[]⟩] && !p.unrun.contains key &&
    (siteRules.drop 2).all fun rule =>
      !p.checks.any (·.key == (.setup,rule)) && !p.unrun.contains (.setup,rule)

/-- A dependency and an explicit component have the same direct check. After a missing
graph and inventory, only the membership comparison skips. An outside use still fails. -/
theorem component_use_status : (active.all fun m =>
    let t := componentSetup m true
    let u := componentSetup m false
    observedGraph t == observedGraph u && [t,u].all fun s =>
      let limited := {s with
        evidence.asil := true, evidence.graph := none, evidence.members := none}
      (prepare s).stored.any (fun p => cleanUse p &&
        p.checks.contains ⟨(.setup,membershipRule),.passed,[]⟩) &&
      (prepare limited).stored.any (fun p => cleanUse p &&
        p.unrun.contains (.setup,membershipRule)) &&
      [s,limited].all fun z => failed {z with evidence.outside := [component]} (.setup,useRule))
    = true := by decide +kernel

/-- A peer's inventory supplies the transitive component in either endpoint order.
The group stores the same independent pass in its member report at the exact bound. -/
theorem peer_inventory_use_status : (active.all fun m =>
    (orders (shared m site)).all fun s =>
      let z := {s with capacity := requiredCapacity s}
      let g := {emptyGroup with mode := m, members := [⟨31,2,2,z⟩], omitted := []}
      let bound := requiredGroupCapacity g
      s.evidence.uses.isEmpty && (observedGraph z).uses.any (·.part == deep) &&
        (prepare z).stored.any cleanUse &&
        (enterGroup {g with capacity := bound}).report.any (fun p =>
          p.members.any (fun o => o.stored.any cleanUse)) &&
        (enterGroup {g with capacity := bound - 1}).preflight == some .storage &&
        (prepare {z with capacity := z.capacity - 1}).stored.isNone &&
        failed {s with evidence.outside := [deep]} (.setup,useRule))
    = true := by decide +kernel

-- A package alone never creates physical work. Off never stores a setup report.
#guard
  let s := componentSetup .locked true
  let t := {s with routes := [{endpoint with dependencies := [pack]}]}
  (observedGraph t).uses.isEmpty && !(plannedKeys t).contains (.setup,useRule) &&
    (prepare {s with mode := .off}).stored.isNone

end AdmissionRegression

/-- (flipped, non-vacuous): the probe's dual-fault setup now carries both causes, in
the order clock first, provider second; the single-fault controls are unchanged. -/
theorem hammer_b_h2_11c_blocked :
    let dual : Setup :=
      { mode := .off, routes := [], evidence := {}, capacity := 64, provider := 7,
        utcNs := none, releaseDay := 100, contract := .package 1 1,
        check := ⟨7, .package 1 1, false⟩, placed := true }
    coreErrors dual =
      [(.transport, .clocks 7 .nonSetter), (.transport, .providerFailed 7 .providerSetter)] ∧
    coreErrors { dual with utcNs := some (100 * 86400 * 10^9) } =
      [(.transport, .providerFailed 7 .providerSetter)] ∧
    coreErrors { dual with check := ⟨7, .package 1 1, true⟩ } =
      [(.transport, .clocks 7 .nonSetter)] := by
  decide

/-- `scopeRules` contains exactly two policy rules. -/
theorem scopeRules_length : scopeRules.length = 2 := rfl

/-- `scopeRules` contains the missing-dimension rule identifier. -/
theorem scopeRules_missing_mem :
    "req~ssr-strict-rule-policy-conflict~2" ∈ scopeRules := by
  simp [scopeRules]

/-- `scopeRules` contains the ambiguous-scope rule identifier. -/
theorem scopeRules_ambiguous_mem :
    "req~ssr-strict-rule-policy-conflict-ambiguous-scope-guarantee~2" ∈ scopeRules := by
  simp [scopeRules]

/-- `scopeRules` has no duplicate rule identifiers. -/
theorem scopeRules_nodup : scopeRules.Nodup := by
  simp [scopeRules]

/-- `boundaries` carries all 11 independent observation-limit entries. -/
theorem boundaries_length : boundaries.length = 11 := rfl

/-- All 11 boundary SIDs in `boundaries` are distinct. -/
theorem boundaries_keys_nodup : (boundaries.map Prod.fst).Nodup := by
  simp [boundaries]

/-- `packageRules` has exactly 3 package-validation rules. -/
theorem packageRules_length : packageRules.length = 3 := rfl

/-- `packageRules` contains the unoffered-package rule. -/
theorem packageRules_unoffered_mem :
    "req~ssr-strict-rule-package-unoffered~1" ∈ packageRules := by
  simp [packageRules]

/-- `packageRules` contains the missing-releaser rule. -/
theorem packageRules_releaser_mem :
    "req~ssr-strict-rule-package-releaser-missing~1" ∈ packageRules := by
  simp [packageRules]

/-- `packageRules` contains the missing-compatibility rule. -/
theorem packageRules_compat_mem :
    "req~ssr-strict-rule-package-compat-missing~1" ∈ packageRules := by
  simp [packageRules]

/-- `groupCitations` begins with `"req~ssr-strict-rule-setup-alive~3"`. -/
theorem groupCitations_head :
    groupCitations.head? = some "req~ssr-strict-rule-setup-alive~3" := rfl

/-- `groupCitations` has length `basicDuties.length + 1`. -/
theorem groupCitations_length :
    groupCitations.length = basicDuties.length + 1 := rfl

/-- `"req~ssr-strict-rule-setup-alive~3"` always belongs to `groupCitations`. -/
theorem groupCitations_alive_mem :
    "req~ssr-strict-rule-setup-alive~3" ∈ groupCitations := List.mem_cons_self

private def strictPositive : StrictWitness :=
  let g : Graph := ⟨[], [⟨.release .element, 1,2,3,4,5,none,0⟩,
    ⟨.release .binding, 6,7,8,9,10,none,0⟩], []⟩
  ⟨[(7,[9],[12])], [7], ⟨7,1,[.init 1],[⟨3,true⟩],[1]⟩, ["req~ssr-mode-one-way~2"],
    (⟨1,true,true⟩,1024), (g,1), (⟨⟨1,4096⟩,.push,1024,0,1,some 1⟩,
    ⟨512,0,10,10,2048,4096⟩), (72,72)⟩

#guard let w := strictPositive
       strictIssue w == none && strictIssue { w with routes := [8] } == some .coverage &&
         strictIssue { w with coverage := [(7,[],[1])] } == some .coverage &&
         strictIssue { w with coverage := [(7,[1],[])] } == some .coverage &&
         strictIssue { w with reset.members := [] } == some .participants &&
         strictIssue { w with reset.participants := [] } == some .participants &&
         strictIssue { w with waits := (w.waits.1,0) } == some .wait &&
         strictIssue { w with citations := ["bad"] } == some .citation &&
         strictIssue { w with returns := (w.returns.1,0) } == some .slots &&
         strictIssue { w with timing := (w.timing.1, { w.timing.2 with ftti := 1 }) } ==
           some .budget && strictIssue { w with header := (72,71) } == some .header

#guard match statusAtChecked "snapshot" [] "bad" with
       | .error (.malformedSid "bad") => true
       | _ => false

end Safety

end UPProtocol
