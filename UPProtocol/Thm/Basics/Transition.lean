import UPProtocol.Spec.Basics.Transition
import UPProtocol.Thm.Basics.Startup
import UPProtocol.Thm.Basics.HeapClasses

/-!
# Per-transport handles and shared startup memories

## Main definitions
`prepare` takes only a setup handle. `start?`, `complete` and `scheduleReturn?` delimit a
schedule-only call. `prepareRoute`, `startAdmitted`, `completeAdmitted` and `return?` delimit the
checked runtime-entry path with joint physical backing, refusal diagnostics, origin reconciliation,
co-resident survival checks and gated startup-report emission.

## Main theorems
`cut_progress`, `admitted_cut_progress`, `earlier_survive`, `untouched_memory`, `stale_alias`,
`schedule_return_order` and `return_order`.
`failed_retired` and `register_fresh` establish permanent identity uniqueness.
`refused_route_unchanged`, `prepareRoute_refusal_diagnostic`, `route_recorded`,
`jointLoad_perm`, `admissible_heap`, `admitted_evidence`, `runtime_handles_admitted`,
`no_report_for_failed_or_later`, `earlier_reports_survive`, `emitted_source`, `emitted_grant`
and `composition_reconciled`.
`emitted_route` links each report to its prepared route and actual co-resident composition.

## up-spec References
basics/resources/modes-and-lifetimes.adoc:444–472, `req~sdk-mode-no-setup-at-runtime~1`,
`req~sdk-mode-stale-init-setup-refusal-named~1`,
`req~sdk-mode-stale-init-setup-refusal-no-change~1`,
basics/resources/startup-memory.adoc:88–100,174–196,335–350,400–403,
`req~sdk-memory-static~2`, `req~sdk-memory-minimal-origin~1`, `req~sdk-memory-heap-origin~1`,
`req~sdk-memory-sealed-on-enter-runtime-all-failure~1`,
basics/resources/startup-capacities.adoc:291–304,553–555,589–605,678–680,
`req~sdk-memory-sealed-earlier-survive~1`, `def~sdk-memory-capacity-sufficiency~1`,
`req~sdk-memory-computed-storage-from-load~2`, `req~sdk-memory-placement-within-computation~1`,
basics/resources/startup-sealing.adoc, `req~sdk-memory-sealing-late-setup-refused~1`,
`req~sdk-memory-sealing-completes-in-time~1`,
basics/resources/heap-refusals-and-reports.adoc:121–201,351–395,514–534,592–633,657–659,
`req~sdk-heap-missing-class-refused~3`, `req~sdk-heap-undeclared-allocation-refused~1`,
`req~sdk-heap-startup-report-class~1`, `req~sdk-heap-startup-report-sources~1`,
`req~sdk-heap-startup-report-provider-policy~1`, `req~sdk-heap-startup-report-guarantee-status~3`,
`req~sdk-heap-startup-report-source-outcomes~1`, `req~sdk-heap-startup-report-provider-outcomes~1`,
basics/resources/memory-providers.adoc:95–104,440–454, `req~sdk-owned-frame-provider-selection~1`,
basics/resources/resource-guarantees.adoc:25,55–78,497–502,513–562,
`req~sdk-guarantee-setup-refusal-status~4`, `def~sdk-guarantee-refusal-record~1`,
`req~sdk-guarantee-setup-refusal-diagnostic~1`.
-/

namespace UPProtocol.Basics.Transition

open Startup

/-- Retaining a setup alias cannot modify an entered transport or its memory. -/
theorem stale_alias (f : Fleet) (h : Handle .setup) (route : Nat) (old : h.input ∈ f.entered) :
    prepare f h route = (f, .stale) := by simp [prepare, old]

/-- Even a fresh identity cannot register after sealing begins. -/
theorem sealed_registration (f : Fleet) (x : Input) (h : (f.memory x.memory).phase ≠ .openMemory) :
    register f x = (f, .sealed) := by simp [register, h]

/-- Every named registration failure preserves every field. -/
theorem registration_unchanged (f : Fleet) (x : Input) (h : (register f x).2 ≠ .recorded) :
    (register f x).1 = f := by
  unfold register at *
  repeat' split at *
  all_goals simp_all

/-- Every named preparation failure preserves every field. -/
theorem preparation_unchanged (f : Fleet) (x : Handle .setup) (route : Nat)
    (h : (prepare f x route).2 ≠ .recorded) : (prepare f x route).1 = f := by
  unfold prepare at *
  repeat' split at *
  all_goals simp_all

/-- A consumed failure leaves earlier successes and previously running transports in runtime. -/
theorem earlier_survive (f : Fleet) (p : Plan) (x : Input) (h : x ∈ p.succeeded ∨ x ∈ f.entered) :
    x ∈ (complete (start f p)).fleet.entered := by simpa [complete, start] using h

/-- Every untaken setup stays live with its original identity. -/
theorem later_survives (f : Fleet) (p : Plan) (x : Input) (h : x ∈ f.live) (later : x ∉ taken p) :
    x ∈ (complete (start f p)).fleet.live := by simp [complete, start, h, later]

/-- Memory used solely by later inputs remains bit-for-bit unchanged. -/
theorem untouched_memory (f : Fleet) (p : Plan) (m : Nat)
    (h : ∀ x ∈ taken p, x.memory ≠ m) : (complete (start f p)).fleet.memory m = f.memory m := by
  have absent : m ∉ targets f p := by simp [targets]; grind
  simp [complete, start, absent]

/-- A schedule-only return witnesses completed sealing for every required memory. -/
theorem schedule_return_order (c : Call) (ok : (scheduleReturn? c).isSome) (m : Nat)
    (h : m ∈ c.required) : (c.fleet.memory m).phase = .frozen := by
  simp [scheduleReturn?, apply_ite Option.isSome] at ok
  exact ok _ h

/-- A checked runtime return witnesses completed sealing for every required memory. -/
theorem return_order (c : AdmittedCall) (ok : (return? c).isSome) (m : Nat)
    (h : m ∈ c.call.required) : (c.call.fleet.memory m).phase = .frozen := by
  simp [return?, apply_ite Option.isSome] at ok
  exact ok _ h

/-- One completion step suffices on the schedule layer. This is an enabledness result only: it
assumes the completion step is eventually scheduled and states no scheduling guarantee. -/
theorem cut_progress (f : Fleet) (p : Plan) :
    (scheduleReturn? (complete (start f p))).isSome := by
  have done (m : Nat) (h : m ∈ targets f p) :
      ((complete (start f p)).fleet.memory m).phase = .frozen := by
    cases hm : (f.memory m).phase <;> simp [complete, start, advance, step, h, hm]
  simp only [scheduleReturn?, apply_ite Option.isSome, Option.isSome_some, Option.isSome_none]
  have all : (complete (start f p)).required.all (fun m =>
      decide (((complete (start f p)).fleet.memory m).phase = .frozen)) = true :=
    List.all_eq_true.mpr fun m h => decide_eq_true (done m h)
  rw [ite_eq_left all]

/-- One completion step suffices for every checked admitted transition call. -/
theorem admitted_cut_progress (f : Fleet) (load : Nat → Load) (p : Plan) (c : AdmittedCall)
    (h : startAdmitted f load p = .ok c) :
    (return? (completeAdmitted c)).isSome := by
  unfold startAdmitted at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i reps _
      cases h
      have done (m : Nat) (hm : m ∈ targets f p) :
          ((complete { start f p with
            fleet := { (start f p).fleet with
              admittedLoads := p.succeeded.map (fun x => (x, load x.setup)) ++ f.admittedLoads
              emittedReports := reps ++ f.emittedReports } }).fleet.memory m).phase = .frozen := by
        cases hph : (f.memory m).phase <;> simp [complete, start, advance, step, hm, hph]
      unfold return? completeAdmitted
      have all : ((complete { start f p with
            fleet := { (start f p).fleet with
              admittedLoads := p.succeeded.map (fun x => (x, load x.setup)) ++ f.admittedLoads
              emittedReports := reps ++ f.emittedReports } }).required.all fun m =>
          decide (((complete { start f p with
            fleet := { (start f p).fleet with
              admittedLoads := p.succeeded.map (fun x => (x, load x.setup)) ++ f.admittedLoads
              emittedReports := reps ++ f.emittedReports } }).fleet.memory m).phase = .frozen)) =
          true :=
        List.all_eq_true.mpr fun m hm => decide_eq_true (done m hm)
      simp [all]

/-- Every consumed input of a multi-call triggers its own memory's cut, even on failure. -/
theorem multi_target (f : Fleet) (p : Plan) (x : Input) (multi : p.multi) (h : x ∈ taken p) :
    x.memory ∈ targets f p := by
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨x, h, rfl⟩, by simp [multi]⟩

/-- Without any consumed setup there is no transition call. -/
theorem empty_refused (f : Fleet) (p : Plan) (empty : taken p = []) :
    start? f p = none := by simp [start?, empty]

/-- A single entry leaves that memory's phase unchanged while a different live setup still needs
it. The memory stays open only if it was open before the call. -/
theorem shared_memory (f : Fleet) (p : Plan) (x : Input) (single : p.multi = false)
    (h : x ∈ f.live) (other : x ∉ taken p) :
    (start f p).fleet.memory x.memory = f.memory x.memory := by
  have absent : x.memory ∉ targets f p := by
    intro mem
    have test := (List.mem_filter.mp mem).2
    simp [single] at test
    exact other (test x h rfl)
  simp [start, absent]

/-- A successful registration is fresh against every identity ever registered,
including setups consumed by an earlier failed transition. -/
theorem register_fresh (f : Fleet) (x : Input) (ok : (register f x).2 = .recorded) :
    ∀ y ∈ known f, y.transport ≠ x.transport ∧ y.setup ≠ x.setup := by
  intro y mem
  unfold register at ok
  split at ok
  · cases ok
  split at ok
  · cases ok
  rename_i h
  have := (List.any_eq_false.mp (Bool.eq_false_iff.mpr h)) y mem
  simp only [Bool.or_eq_true, beq_iff_eq, not_or] at this
  exact this

/-- A consumed failed setup is retired permanently by the transition. -/
theorem failed_retired (f : Fleet) (p : Plan) (x : Input) (failed : p.failed = some x) :
    x ∈ known (start f p).fleet := by
  simp [known, start, failed]

/-- Any later registration reusing a retired setup number is refused by name. -/
theorem retired_not_reused (f : Fleet) (p : Plan) (x y : Input) (failed : p.failed = some x)
    (same : y.setup = x.setup) : (register (start f p).fleet y).2 ≠ .recorded := by
  intro ok
  exact (register_fresh _ y ok x (failed_retired f p x failed)).2 same.symm

/-- A refused heap route, like every other preparation failure, changes nothing. -/
theorem refused_route_unchanged (f : Fleet) (h : Handle .setup) (r : Heap.Route)
    (bad : (prepareRoute f h r).2 ≠ .recorded) : (prepareRoute f h r).1 = f := by
  have base := preparation_unchanged f h r.id
  unfold prepareRoute prepareRouteIn at bad ⊢
  rcases hp : prepare f h r.id with ⟨g, res⟩
  simp only [hp] at base bad ⊢
  by_cases hr : res = .recorded
  · subst hr
    cases hprep : Heap.prepareIn [] r with
    | ok _ => simp [hprep] at bad
    | error _ => simp
  · simp only [hr, ↓reduceIte] at bad ⊢
    exact base hr

/-- Setup refusal propagates the complete `Heap.Refusal` without erasure: fleet state stays
unchanged, the route name and all issues are preserved, and every failing required scope carries
its keyed `(true, false, false)` diagnostic entry (`CA-02-B04`,
`req~sdk-guarantee-setup-refusal-status~4`, `def~sdk-guarantee-refusal-record~1`,
`req~sdk-guarantee-setup-refusal-diagnostic~1`). -/
theorem prepareRoute_refusal_diagnostic (f : Fleet) (h : Handle .setup) (r : Heap.Route)
    (ref : Heap.Refusal) (live : (prepare f h r.id).2 = .recorded)
    (bad : Heap.prepare r = .error ref) :
    prepareRoute f h r = (f, .refused ref) ∧
    ref.route = r.id ∧ ref.issues = Heap.issues r .eachPart ∧ ref.issues ≠ [] ∧
    ∀ k ∈ Heap.conflicts r,
      Heap.statusRow r k ∈ ref.diagnostic ∧ (Heap.statusRow r k).request.key = k ∧
      (Heap.statusRow r k).request.required = true ∧
      (Heap.statusRow r k).established = false ∧ (Heap.statusRow r k).admitted = false := by
  have hcomp := Heap.refusal_complete ref bad
  refine ⟨?_, hcomp⟩
  unfold prepareRoute prepareRouteIn
  rcases hp : prepare f h r.id with ⟨g, res⟩
  simp only [hp] at live
  subst live
  have hbad : Heap.prepareIn [] r = .error ref := bad
  simp [hbad]

/-- A recorded route identity always carries its admitted heap record. -/
theorem route_recorded (f : Fleet) (h : Handle .setup) (r : Heap.Route)
    (ok : (prepareRoute f h r).2 = .recorded) :
    heapOk r ∧ (h.input.setup, r) ∈ (prepareRoute f h r).1.routes ∧
      (h.input.setup, r.id) ∈ (prepareRoute f h r).1.prepared := by
  unfold prepareRoute prepareRouteIn at ok ⊢
  rcases hp : prepare f h r.id with ⟨g, res⟩
  simp only [hp] at ok ⊢
  by_cases hr : res = .recorded
  · subst hr
    have pr : (h.input.setup, r.id) ∈ g.prepared := by
      unfold prepare at hp
      repeat' split at hp
      all_goals simp only [Prod.mk.injEq, reduceCtorEq, and_false] at hp
      obtain ⟨rfl, -⟩ := hp
      exact List.mem_cons_self ..
    cases hprep : Heap.prepareIn [] r with
    | ok w =>
      have hok : heapOk r = true := by
        change (Heap.prepareIn [] r).toOption.isSome = true
        simp [hprep, Except.toOption]
      simp [hok, pr]
    | error _ => simp [hprep] at ok
  · simp [hr] at ok

/-- Simultaneous joint load on memory `m` is invariant under any reordering of the pending setups
(`CA-02-B01`). -/
theorem jointLoad_perm (f : Fleet) (load : Nat → Load) {p₁ p₂ : List Input} (h : p₁.Perm p₂)
    (m : Nat) : jointLoad f load p₁ m = jointLoad f load p₂ m := by
  unfold jointLoad
  apply load_sum_perm
  exact List.Perm.append_left _ ((h.filter _).map _)

/-- For the disjoint layout, the caller supplies one aggregate per setup. Given that premise,
joint admission accounts for every route peak plus all existing owner commitments. -/
theorem jointLoad_aggregate (f : Fleet) (load : Nat → Load) (pending : List Input) (m : Nat)
    (peak : Input → Heap.Route → Load)
    (declared : ∀ x ∈ pending, load x.setup = Load.sum ((setupRoutes f x.setup).map (peak x))) :
    jointLoad f load pending m =
      Load.sum ((f.entered.filter (·.memory == m)).map (committedLoad f load) ++
        (pending.filter (·.memory == m)).map
          (fun x => Load.sum ((setupRoutes f x.setup).map (peak x)))) := by
  unfold jointLoad
  dsimp only
  apply congrArg Load.sum
  apply congrArg (List.append _)
  exact List.map_congr_left fun x hx => declared x (List.mem_filter.mp hx).1

private theorem checkSetupRoutes_ok (x : Input) (comp : List (Input × Heap.Peer))
    (rs : List Heap.Route) (reps : List Heap.Report)
    (h : checkSetupRoutes x comp rs = .ok reps) :
    (∀ r ∈ rs, Nonempty (Heap.PreparedIn (peersFor comp x r) r) ∧
      ∀ c ∈ r.survival, c.required = true → Heap.survivesIn r (peersFor comp x r) c) ∧
    (∀ rep ∈ reps, ∀ row ∈ rep.scopes, row.request.required → row.established ∧ row.admitted) := by
  induction rs generalizing reps with
  | nil => cases h; simp
  | cons r rs ih =>
    unfold checkSetupRoutes at h
    dsimp only at h
    split at h
    · cases h
    · rename_i w _
      split at h
      · cases h
      · rename_i tail ht
        cases h
        obtain ⟨routes, rows⟩ := ih tail ht
        exact ⟨List.forall_mem_cons.mpr ⟨⟨⟨w⟩, Heap.prepared_survival_in w⟩, routes⟩,
          List.forall_mem_cons.mpr ⟨Heap.required_row_in w, rows⟩⟩

private theorem checkSetup_ok {f : Fleet} {load : Nat → Load} {pending : List Input}
    {comp : List (Input × Heap.Peer)} {x : Input} {rep : TransportReport}
    (h : checkSetup f load pending comp x = .ok rep) :
    sufficient (f.memory x.memory) (jointLoad f load pending x.memory) ∧
    inventoryMatches f x ∧ sourcesMatch (f.memory x.memory) rep.setup ∧
    rep.setup = setupSites f x ∧
    checkSetupRoutes x comp (setupRoutes f x.setup) = .ok rep.routes := by
  unfold checkSetup at h
  dsimp only at h
  split at h
  · cases h
  rename_i backing
  repeat' split at h
  all_goals first | cases h; done | skip
  rename_i routes inv src
  cases h
  exact ⟨by simpa using backing, by simpa using inv, by simpa using src, rfl, routes⟩

private theorem checkSetups_mem (f : Fleet) (load : Nat → Load) (pending : List Input)
    (comp : List (Input × Heap.Peer)) (xs : List Input) (reps : List (Input × TransportReport))
    (h : checkSetups f load pending comp xs = .ok reps) :
    reps.map (·.1) = xs ∧
      ∀ entry ∈ reps, checkSetup f load pending comp entry.1 = .ok entry.2 := by
  induction xs generalizing reps with
  | nil => cases h; simp
  | cons x rest ih =>
    unfold checkSetups at h
    split at h
    · cases h
    · rename_i rep hx
      split at h
      · cases h
      · rename_i tail ht
        cases h
        obtain ⟨hmap, hall⟩ := ih tail ht
        exact ⟨by simp [hmap], List.forall_mem_cons.mpr ⟨hx, hall⟩⟩

private theorem checkPlan_ok {f : Fleet} {load : Nat → Load} {p : Plan}
    {reps : List (Input × TransportReport)} (h : checkPlan f load p = .ok reps) :
    let comp := compositionRoutes f p.succeeded
    (reps.map (·.1) = p.succeeded ∧
      ∀ entry ∈ reps, checkSetup f load p.succeeded comp entry.1 = .ok entry.2) ∧
    checkEnteredSurvival f comp f.entered = .ok () := by
  unfold checkPlan at h
  dsimp only at h ⊢
  split at h
  · cases h
  · rename_i rs hs
    split at h
    · cases h
    · rename_i he
      cases h
      exact ⟨checkSetups_mem _ _ _ _ _ _ hs, he⟩

/-- Admission establishes the exact checked inventory and joint usable capacity independently
of membership in a possibly empty list of route identifiers. -/
theorem admissible_inventory (f : Fleet) (load : Nat → Load) (x : Input) (pending : List Input)
    (ok : admissible f load x pending) :
    inventoryMatches f x ∧ sufficient (f.memory x.memory) (jointLoad f load pending x.memory) ∧
      sourcesMatch (f.memory x.memory) (setupSites f x) := by
  unfold admissible at ok
  cases hc : checkSetup f load pending (compositionRoutes f pending) x with
  | error _ => simp [hc, Except.toOption] at ok
  | ok rep =>
    obtain ⟨cap, inv, src, eq, _⟩ := checkSetup_ok hc
    exact ⟨inv, cap, eq ▸ src⟩

/-- Exact matching requires a checked preparation for this input, even in the route-free case. -/
theorem preparation_witness (f : Fleet) (x : Input) (ok : inventoryMatches f x) :
    (∃ p ∈ f.preparations, p.owner = x) ∧
    (f.preparations.filter (·.owner == x)).map (·.route) =
      if (setupRoutes f x.setup).isEmpty then [none] else (setupRoutes f x.setup).map some := by
  simp only [inventoryMatches, decide_eq_true_eq] at ok
  refine ⟨?_, ok.2.2⟩
  have cert := ok.2.2
  cases h : (f.preparations.filter (·.owner == x)) with
  | nil => cases hr : setupRoutes f x.setup <;> simp [h, hr] at cert
  | cons p ps =>
    have hp := List.mem_filter.mp (show p ∈ f.preparations.filter (·.owner == x) by simp [h])
    exact ⟨p, hp.1, by simpa using hp.2⟩

/-- Each prepared ID corresponds to a verified route under the actual peer composition.
Usable capacity and the upper bound on all charged reservations are independent. -/
theorem admissible_heap (f : Fleet) (load : Nat → Load) (x : Input) (pending : List Input)
    (ok : admissible f load x pending) (id : Nat) (mem : (x.setup, id) ∈ f.prepared) :
    (∃ r, (x.setup, r) ∈ f.routes ∧ r.id = id ∧
        Nonempty (Heap.PreparedIn (peersFor (compositionRoutes f pending) x r) r) ∧
        ∀ c ∈ r.survival, c.required = true →
          Heap.survivesIn r (peersFor (compositionRoutes f pending) x r) c = true) ∧
      sourcesMatch (f.memory x.memory) (setupSites f x) ∧
      coversLoad (usable (f.memory x.memory)) (jointLoad f load pending x.memory) = true ∧
      placedBudget (jointLoad f load pending x.memory) ≤ (f.memory x.memory).linked.budget ∧
      reservedBytes (f.memory x.memory).linked ≤ (f.memory x.memory).linked.budget := by
  obtain ⟨inv, cap, src⟩ := admissible_inventory f load x pending ok
  simp only [sufficient, wellBacked, Bool.and_eq_true, decide_eq_true_eq] at cap
  have hcov := cap.2
  simp only [coversLoad, Bool.and_eq_true, decide_eq_true_eq] at hcov
  refine ⟨?_, src, cap.2, hcov.1.1.1.1.1.1.1.1.2, cap.1.2⟩
  have idMem : id ∈ (f.prepared.filter (·.1 == x.setup)).map (·.2) :=
    List.mem_map.mpr ⟨(x.setup, id), List.mem_filter.mpr ⟨mem, by simp⟩, rfl⟩
  simp only [inventoryMatches, decide_eq_true_eq] at inv
  rw [inv.2.1] at idMem
  obtain ⟨r, hr, eq⟩ := List.mem_map.mp idMem
  refine ⟨r, ?_, eq, ?_⟩
  · obtain ⟨⟨s, r'⟩, hm, rfl⟩ := List.mem_map.mp hr
    obtain ⟨hm', hs⟩ := List.mem_filter.mp hm
    have : s = x.setup := by simpa using hs
    exact this ▸ hm'
  · unfold admissible at ok
    cases hc : checkSetup f load pending (compositionRoutes f pending) x with
    | error _ => simp [hc, Except.toOption] at ok
    | ok rep =>
      exact (checkSetupRoutes_ok _ _ _ _ (checkSetup_ok hc).2.2.2.2).1 r hr

/-- Empty storage never satisfies admission, even with an arbitrarily large budget. -/
theorem empty_memory_not_admissible (f : Fleet) (load : Nat → Load) (x : Input)
    (pending : List Input) (hReg : (f.memory x.memory).linked.regions = [])
    (hObj : (f.memory x.memory).linked.objects = []) :
    admissible f load x pending = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have cap := (admissible_inventory _ _ _ _ ok).2.1
  simp [sufficient, coversLoad, usable, hReg, hObj, bytesKind] at cap

/-- An admitted call witnesses schedule acceptance, exact plan identity, persisted load
commitments, emitted startup reports matching `p.succeeded`, and joint admission for every entered
setup (`CA-02-B01`, `CA-02-B03`, `CA-02-B05`). -/
theorem admitted_evidence (f : Fleet) (load : Nat → Load) (p : Plan) (c : AdmittedCall)
    (h : startAdmitted? f load p = some c) :
    (start? f p).isSome ∧ c.call.plan = p ∧ c.before = f ∧ c.load = load ∧
      c.reports.map (·.1) = p.succeeded ∧
      (∀ x ∈ p.succeeded, admissible f load x p.succeeded) ∧
      (∀ x ∈ p.succeeded, (x, load x.setup) ∈ c.call.fleet.admittedLoads) := by
  unfold startAdmitted? startAdmitted at h
  split at h
  · simp [Except.toOption] at h
  · rename_i c0 hStart
    split at h
    · simp [Except.toOption] at h
    · rename_i reps hChk
      simp only [Except.toOption, Option.some.injEq] at h
      subst c
      obtain ⟨hmap, hall⟩ := (checkPlan_ok hChk).1
      refine ⟨by simp [hStart], rfl, rfl, rfl, hmap, ?_, ?_⟩
      · intro x hx
        rw [← hmap] at hx
        obtain ⟨entry, mem, rfl⟩ := List.mem_map.mp hx
        simp [admissible, hall entry mem, Except.toOption]
      · intro x hx
        exact List.mem_append_left _ (List.mem_map.mpr ⟨x, hx, rfl⟩)

/-- Every returned handle has an owner-bound preparation and simultaneous usable backing.
There is no route-membership hypothesis, including on transports with no runtime routes. -/
theorem runtime_handles_admitted (c : AdmittedCall) (ret : AdmittedReturn)
    (hret : return? (completeAdmitted c) = some ret) :
    ret.reports.map (·.1) = ret.handles.map (·.input) ∧
    ∀ hd ∈ ret.handles,
      admissible c.before c.load hd.input c.call.plan.succeeded ∧
      (∃ p ∈ c.before.preparations, p.owner = hd.input) ∧
      sufficient (c.before.memory hd.input.memory)
        (jointLoad c.before c.load c.call.plan.succeeded hd.input.memory) := by
  obtain ⟨hmap, hall⟩ := (checkPlan_ok c.admitted).1
  unfold return? at hret
  split at hret
  · cases hret
    refine ⟨by simp [completeAdmitted, complete, hmap, Function.comp_def], ?_⟩
    intro hd hmem
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hmem
    have hx' : x ∈ c.call.plan.succeeded := hx
    rw [← hmap] at hx'
    obtain ⟨entry, mem, rfl⟩ := List.mem_map.mp hx'
    have hok := hall entry mem
    have hv := checkSetup_ok hok
    have ha : admissible c.before c.load entry.1 c.call.plan.succeeded := by
      simp [admissible, hok, Except.toOption]
    exact ⟨ha, (preparation_witness _ _ hv.2.1).1, hv.1⟩
  · cases hret

private theorem checked_report (x : Input) (comp : List (Input × Heap.Peer))
    (rs : List Heap.Route) (reps : List Heap.Report)
    (ok : checkSetupRoutes x comp rs = .ok reps) (rep : Heap.Report) (hr : rep ∈ reps) :
    ∃ r ∈ rs, ∃ w : Heap.PreparedIn (peersFor comp x r) r,
      rep = Heap.startupReportIn (peersFor comp x r) r w := by
  induction rs generalizing reps with
  | nil => cases ok; cases hr
  | cons r rs ih =>
    unfold checkSetupRoutes at ok
    dsimp only at ok
    split at ok
    · cases ok
    · rename_i w _
      split at ok
      · cases ok
      · rename_i tail ht
        cases ok
        rcases List.mem_cons.mp hr with eq | mem
        · exact ⟨r, List.mem_cons_self .., w, eq⟩
        · obtain ⟨other, h, hw⟩ := ih tail ht mem
          exact ⟨other, List.mem_cons_of_mem _ h, hw⟩

/-- Every emitted route report is calculated from a checked inventory in the actual
composition. This transports the site, permit, exposure and guarantee proofs to entry. -/
theorem emitted_route (c : AdmittedCall) (entry : Input × TransportReport)
    (mem : entry ∈ c.reports) (rep : Heap.Report) (hr : rep ∈ entry.2.routes) :
    let comp := compositionRoutes c.before c.call.plan.succeeded
    ∃ r ∈ setupRoutes c.before entry.1.setup, ∃ w : Heap.PreparedIn (peersFor comp entry.1 r) r,
      rep = Heap.startupReportIn (peersFor comp entry.1 r) r w := by
  have ok := checkSetup_ok ((checkPlan_ok c.admitted).1.2 entry mem)
  exact checked_report _ _ _ _ ok.2.2.2.2 rep hr

/-- A checked emission reports every required guarantee with all three flags true. -/
theorem emitted_required (c : AdmittedCall) (entry : Input × TransportReport)
    (mem : entry ∈ c.reports) (rep : Heap.Report) (hr : rep ∈ entry.2.routes)
    (row : Heap.Coverage) (hw : row ∈ rep.scopes) (req : row.request.required) :
    row.established ∧ row.admitted := by
  have ok := checkSetup_ok ((checkPlan_ok c.admitted).1.2 entry mem)
  exact (checkSetupRoutes_ok _ _ _ _ ok.2.2.2.2).2 rep hr row hw req

/-- No distinct simultaneous or prior owner disappears because its route ID is reused. -/
theorem other_owner_included (f : Fleet) (pending : List Input) (x y : Input)
    (other : y ≠ x) (owner : y ∈ f.entered ++ pending) (r co : Heap.Route)
    (mem : co ∈ setupRoutes f y.setup) :
    co.peer ∈ peersFor (compositionRoutes f pending) x r := by
  refine List.mem_map.mpr ⟨(y, co.peer), List.mem_filter.mpr ⟨?_, by simp [other]⟩, rfl⟩
  exact List.mem_flatMap.mpr ⟨y, owner, List.mem_append_left _ (List.mem_map.mpr ⟨co, mem, rfl⟩)⟩

/-- A setup-only owner contributes real dependencies without adding a runtime binding. -/
theorem setup_only_included (f : Fleet) (pending : List Input) (x : Input) (r : Heap.Route)
    (cert : Preparation) (mem : cert ∈ f.preparations) (noneHere : cert.route = none)
    (owner : cert.owner ∈ f.entered ++ pending) :
    (⟨cert.process, none, [], cert.sites⟩ : Heap.Peer) ∈
      peersFor (compositionRoutes f pending) x r := by
  refine List.mem_map.mpr ⟨(cert.owner, ⟨cert.process, none, [], cert.sites⟩),
    List.mem_filter.mpr ⟨?_, by simp⟩, rfl⟩
  exact List.mem_flatMap.mpr ⟨cert.owner, owner, List.mem_append_right _
    (List.mem_map.mpr ⟨cert, List.mem_filter.mpr ⟨mem, by simp [noneHere]⟩, rfl⟩)⟩

/-- Even a previous entrant's setup-only evidence must match the current backing contracts.
A newly added or altered reliance cannot be hidden behind an older preparation. -/
theorem prior_checked (c : AdmittedCall) (x : Input) (hx : x ∈ c.before.entered) :
    sourcesMatch (c.before.memory x.memory) (setupSites c.before x) ∧
    ∃ reps, checkSetupRoutes x (compositionRoutes c.before c.call.plan.succeeded)
      (setupRoutes c.before x.setup) = .ok reps := by
  have chk := (checkPlan_ok c.admitted).2
  generalize c.before.entered = xs at chk hx
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    unfold checkEnteredSurvival at chk
    split at chk
    · cases chk
    split at chk
    · cases chk
    rename_i src
    split at chk
    · cases chk
    rename_i reps h
    rcases List.mem_cons.mp hx with rfl | rest
    · exact ⟨by simpa using src, reps, h⟩
    · exact ih chk rest

/-- Every owner used in a successful survival composition reconciles its entire intake.
This also covers route-free peers, in either order and across successive calls. -/
theorem composition_reconciled (c : AdmittedCall) (x : Input)
    (owner : x ∈ c.before.entered ++ c.call.plan.succeeded) :
    sourcesMatch (c.before.memory x.memory) (setupSites c.before x) := by
  rcases List.mem_append.mp owner with old | fresh
  · exact (prior_checked c x old).1
  obtain ⟨order, each⟩ := (checkPlan_ok c.admitted).1
  rw [← order] at fresh
  obtain ⟨entry, mem, rfl⟩ := List.mem_map.mp fresh
  obtain ⟨_, _, src, eq, _⟩ := checkSetup_ok (each entry mem)
  exact eq ▸ src

/-- Earlier owners' claims survive only after rechecking all newly co-resident operations. -/
theorem prior_survival (c : AdmittedCall) (x : Input) (hx : x ∈ c.before.entered)
    (r : Heap.Route) (mem : r ∈ setupRoutes c.before x.setup)
    (claim : Heap.SurvivalClaim) (hc : claim ∈ r.survival) (req : claim.required) :
    Heap.survivesIn r (peersFor (compositionRoutes c.before c.call.plan.succeeded) x r) claim := by
  obtain ⟨reps, h⟩ := (prior_checked c x hx).2
  exact (checkSetupRoutes_ok _ _ _ reps h).1 _ mem |>.2 claim hc req

/-- One honest citation cannot mask an inconsistent second citation, including for a named
static bank. Both acquisition and failure-disposition outcomes are part of the policy. -/
theorem disclosed_policies (sites : List Heap.SetupSite) (src : BackingSource)
    (ok : disclosed sites src) :
    (∃ s ∈ sites, s.actor = sourceActor src.id src.origin) ∧
    ∀ s ∈ sites, s.actor = sourceActor src.id src.origin →
      s.acquisition = src.acquisition ∧ s.disposition = src.disposition := by
  simp only [disclosed, Bool.and_eq_true, List.all_eq_true] at ok
  refine ⟨by simpa using ok.1.2, fun s hm ha => ?_⟩
  simpa using ok.2 s (List.mem_filter.mpr ⟨hm, by simp [ha]⟩)

/-- A named static source cannot be silent, even on a transport with no runtime routes. -/
theorem static_source_required (src : BackingSource) (h : src.origin = .staticNonHeap)
    (sites : List Heap.SetupSite) (ok : disclosed sites src) :
    ∃ s ∈ sites, s.actor = .source src.id ∧ s.acquisition = src.acquisition ∧
      s.disposition = src.disposition := by
  obtain ⟨⟨s, mem, who⟩, all⟩ := disclosed_policies sites src ok
  exact ⟨s, mem, by simpa [h, sourceActor] using who, all s mem who⟩

/-- Every pending or handled reliance, of any origin, selects one configured source and
is disclosed with the exact contract in the transport report. -/
theorem emitted_source (c : AdmittedCall) (entry : Input × TransportReport)
    (mem : entry ∈ c.reports) (id : Nat) (orig : Origin) (contract : Option BackingSource)
    (used : (id, orig, contract) ∈ reliance (c.before.memory entry.1.memory)) :
    ∃ src, contract = some src ∧ src.id = id ∧ src.origin = orig ∧ orig.matchesKey id ∧
      (c.before.memory entry.1.memory).selects id orig src ∧ disclosed entry.2.setup src ∧
      ∃ site ∈ entry.2.setup, site.actor = sourceActor id orig ∧
        site.acquisition = src.acquisition ∧ site.disposition = src.disposition := by
  have ok := (checkSetup_ok ((checkPlan_ok c.admitted).1.2 entry mem)).2.2.1
  simp only [sourcesMatch, Bool.and_eq_true, List.all_eq_true] at ok
  have use := ok.2 _ used
  unfold sourceMatches at use
  cases contract with
  | none => simp at use
  | some src =>
    simp only [Option.any_some, Bool.and_eq_true] at use
    have ident := selected_identity _ _ _ _ use.1
    obtain ⟨⟨s, hs, ha⟩, all⟩ := disclosed_policies _ _ use.2
    exact ⟨src, rfl, ident.1, ident.2.1, ident.2.2.1, use.1, use.2, s, hs,
      by simpa [ident.1, ident.2.1] using ha, all s hs ha⟩

/-- Every non-static grant has a handled witness. For a static region supplied through
a named request, use that request as the witness. Caller-provided static regions need none. -/
theorem emitted_grant (c : AdmittedCall) (entry : Input × TransportReport)
    (mem : entry ∈ c.reports) (reg : Region)
    (linked : reg ∈ (c.before.memory entry.1.memory).linked.regions)
    (named : reg.origin = .staticNonHeap →
      ∃ rec ∈ (c.before.memory entry.1.memory).history,
        rec.outcome = .linked reg.id ∧ rec.grant = some reg ∧ rec.origin = reg.origin) :
    ∃ rec ∈ (c.before.memory entry.1.memory).history,
      rec.grant = some reg ∧ rec.outcome = .linked reg.id ∧
      ∃ src, rec.contract = some src ∧ src.id = rec.provider ∧ src.origin = reg.origin ∧
        reg.origin.matchesKey rec.provider ∧ ∃ site ∈ entry.2.setup,
          site.actor = sourceActor rec.provider reg.origin ∧ site.acquisition = src.acquisition ∧
          site.disposition = src.disposition := by
  have grantExists : ∃ rec ∈ (c.before.memory entry.1.memory).history,
      rec.outcome = .linked reg.id ∧ rec.grant = some reg ∧ rec.origin = reg.origin := by
    by_cases h : reg.origin = .staticNonHeap
    · exact named h
    have ok := (checkSetup_ok ((checkPlan_ok c.admitted).1.2 entry mem)).2.2.1
    simp only [sourcesMatch, Bool.and_eq_true, List.all_eq_true] at ok
    obtain ⟨rec, hr, out, grant, orig, _⟩ := heap_grant_witness _ reg h (ok.1.2 _ linked)
    exact ⟨rec, hr, out, grant, orig⟩
  obtain ⟨rec, h, outcome, grant, orig⟩ := grantExists
  have used : (rec.provider, rec.origin, rec.contract) ∈
      reliance (c.before.memory entry.1.memory) :=
    List.mem_append_left _ (List.mem_map.mpr ⟨rec, h, rfl⟩)
  rw [orig] at used
  obtain ⟨src, hc, hi, ho, key, _, _, pol⟩ := emitted_source c entry mem _ _ _ used
  exact ⟨rec, h, grant, outcome, src, hc, hi, ho, key, pol⟩

/-- Emitted startup reports are produced for exactly the entered transports and never for any
failed or untaken setup (`CA-02-B05`). -/
theorem no_report_for_failed_or_later (c : AdmittedCall) (y : Input)
    (hy : y ∈ c.call.plan.failed.toList ++ c.call.plan.later) :
    y ∉ c.reports.map (·.1) := by
  have hmap := (checkPlan_ok c.admitted).1.1
  rw [hmap]
  have hStart := c.started
  unfold start? at hStart
  dsimp only at hStart
  split at hStart
  · rename_i hcond
    have hnodup : (c.call.plan.succeeded ++
        (c.call.plan.failed.toList ++ c.call.plan.later)).Nodup := by
      simpa [taken, List.append_assoc] using hcond.2.1
    intro hmem
    exact (List.nodup_append.mp hnodup).2.2 y hmem y hy rfl
  · simp at hStart

/-- Prior emitted startup reports survive any later admitted transition, including one ending in a
partial multi-transport failure (`CA-02-B05`). -/
theorem earlier_reports_survive (f : Fleet) (load : Nat → Load) (p : Plan) (c : AdmittedCall)
    (h : startAdmitted f load p = .ok c) (entry : Input × TransportReport)
    (old : entry ∈ f.emittedReports) :
    entry ∈ (completeAdmitted c).call.fleet.emittedReports := by
  unfold startAdmitted at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h
      simp [completeAdmitted, complete, old]

namespace Regression

/-- A route with no used wire, which `Heap.prepare` refuses. -/
def disconnected : Heap.Route :=
  { id := 5, native := false, declared := some .class1NoHeap,
    transport := (1, { declaration := { stated := some .class1NoHeap } }), wires := [],
    allocating := [] }
/-- A nonallocating route with one used wire, which `Heap.prepare` admits. -/
def connected : Heap.Route :=
  { disconnected with
    id := 6
    wires := [⟨2, { declaration := { stated := some .class1NoHeap } },
      { declaration := { stated := some .class1NoHeap } }, true, false⟩] }
/-- A connected route requiring unestablished binding acquisition (`CA-02-B04`). -/
def unestablishedAcq : Heap.Route :=
  { connected with
    id := 7
    guarantees := [⟨.binding 1, .part, .acquire, true, none⟩] }
/-- One live setup on memory 0. -/
def x : Input := ⟨1, 1, 0⟩
/-- A second live setup sharing memory 0 (`CA-02-B01`). -/
def x2 : Input := ⟨2, 2, 0⟩
/-- A third live setup on memory 1 (`CA-02-B05`). -/
def x3 : Input := ⟨3, 3, 1⟩
/-- A light declared load. -/
def light : Load := ⟨1, 1, 1, 1, 1, 1, 0⟩
/-- Four disjoint queued 256-byte frames (`placedBudget = 1104`). -/
def fourFrames : Load := ⟨4, 0, 0, 0, 0, 0, 0⟩
/-- Eight disjoint queued 256-byte frames (`placedBudget = 2128`). -/
def eightFrames : Load := ⟨8, 0, 0, 0, 0, 0, 0⟩
/-- Empty memory with a budget only — no placed regions or objects (`CA-02-B02`). -/
def emptyFleet : Fleet := { live := [x], memory := fun _ => { linked := { budget := 4096 } } }
/-- Genuinely backed memory covering `light` (`CA-02-B02`). -/
def backedFleet : Fleet :=
  { live := [x], memory := fun _ => backedMemory light }
/-- Shared memory 0 backed for four frames (`1,104 B`) with two live setups (`CA-02-B01`). -/
def shared4Fleet : Fleet :=
  { live := [x, x2], memory := fun _ => backedMemory fourFrames }
/-- Shared memory 0 backed for eight frames (`2,128 B`) with two live setups (`CA-02-B01`). -/
def shared8Fleet : Fleet :=
  { live := [x, x2], memory := fun _ => backedMemory eightFrames }
/-- The single-entry plan for `x`. -/
def one : Plan := { succeeded := [x], multi := false }

-- CA-02-B02: empty storage with a nonzero budget (and `Memory.initial`) is refused even for an
-- admitted route; genuinely placed aligned disjoint backing passes and returns a runtime handle.
#guard placedBudget fourFrames = 1104 && placedBudget eightFrames = 2128
#guard !coversLoad (Memory.initial fourFrames).linked fourFrames
#guard coversLoad (backedFigures light) light
#guard coversLoad (backedFigures fourFrames) fourFrames
#guard coversLoad (backedFigures eightFrames) eightFrames
#guard (startAdmitted (prepareRoute emptyFleet (Handle.setup x) connected).1
  (fun _ => light) one).toOption.isNone
#guard (startAdmitted (prepareRoute { live := [x], memory := fun _ => Memory.initial fourFrames }
  (Handle.setup x) connected).1 (fun _ => fourFrames) one).toOption.isNone
#guard ((startAdmitted? (prepareRoute backedFleet (Handle.setup x) connected).1
  (fun _ => light) one).bind (return? ∘ completeAdmitted)).any
    fun ret => ret.handles.length == 1 && ret.reports.length == 1
-- Load beyond backed capacity is refused with `.insufficientBacking`.
#guard match startAdmitted (prepareRoute backedFleet (Handle.setup x) connected).1
    (fun _ => ⟨100, 0, 0, 0, 0, 0, 0⟩) one with
  | .error (.insufficientBacking 0 _ _) => true
  | _ => false

-- CA-02-B01: two setups sharing 1,104-byte (4-frame) memory fail both simultaneously (in both
-- orders) and staggered (in both orders); 2,128-byte (8-frame) backing admits both orders.
private def prepTwo (base : Fleet) : Fleet :=
  let (f1, _) := prepareRoute base (Handle.setup x) connected
  (prepareRoute f1 (Handle.setup x2) connected).1

#guard match startAdmitted (prepTwo shared4Fleet) (fun _ => fourFrames)
    { succeeded := [x, x2], multi := true } with
  | .error (.insufficientBacking 0 req 1104) => req == eightFrames
  | _ => false
#guard match startAdmitted (prepTwo shared4Fleet) (fun _ => fourFrames)
    { succeeded := [x2, x], multi := true } with
  | .error (.insufficientBacking 0 req 1104) => req == eightFrames
  | _ => false
#guard match startAdmitted (prepTwo shared4Fleet) (fun _ => fourFrames)
    { succeeded := [x], multi := false } with
  | .ok c1 =>
    match startAdmitted c1.call.fleet (fun _ => fourFrames)
        { succeeded := [x2], multi := false } with
    | .error (.insufficientBacking 0 req 1104) => req == eightFrames
    | _ => false
  | .error _ => false
#guard match startAdmitted (prepTwo shared4Fleet) (fun _ => fourFrames)
    { succeeded := [x2], multi := false } with
  | .ok c1 =>
    match startAdmitted c1.call.fleet (fun _ => fourFrames)
        { succeeded := [x], multi := false } with
    | .error (.insufficientBacking 0 req 1104) => req == eightFrames
    | _ => false
  | .error _ => false
#guard (startAdmitted? (prepTwo shared8Fleet) (fun _ => fourFrames)
  { succeeded := [x, x2], multi := true }).isSome
#guard (startAdmitted? (prepTwo shared8Fleet) (fun _ => fourFrames)
  { succeeded := [x2, x], multi := true }).isSome
#guard match startAdmitted (prepTwo shared8Fleet) (fun _ => fourFrames)
    { succeeded := [x], multi := false } with
  | .ok c1 => (startAdmitted? c1.call.fleet (fun _ => fourFrames)
      { succeeded := [x2], multi := false }).isSome
  | .error _ => false

-- CA-02-B03: schedule-only `prepare`/`start?`/`scheduleReturn?` returns plain `Input`s, never
-- `Handle .runtime`; checked `startAdmitted` rejects a bare-prepared disconnected route.
#guard !heapOk disconnected && heapOk connected
#guard ((start? (prepare backedFleet (Handle.setup x) disconnected.id).1 one).bind
  (scheduleReturn? ∘ complete)).any fun r => r.1 == [x]
#guard startAdmitted (prepare backedFleet (Handle.setup x) disconnected.id).1
  (fun _ => light) one |>.toOption |>.isNone
#guard match startAdmitted (prepare backedFleet (Handle.setup x) disconnected.id).1
    (fun _ => light) one with
  | .error (.missingRouteRecord 1 5) => true
  | _ => false

-- CA-02-B04: `prepareRoute` preserves full `Heap.Refusal` (route name, causes, and keyed
-- `(true, false, false)` diagnostic entries) and distinguishes distinct failing routes.
#guard match prepareRoute backedFleet (Handle.setup x) disconnected,
             prepareRoute backedFleet (Handle.setup x) unestablishedAcq with
  | (f1, .refused ref1), (f2, .refused ref2) =>
    f1.prepared == backedFleet.prepared && f2.prepared == backedFleet.prepared &&
    f1.routes.length == backedFleet.routes.length &&
    f2.routes.length == backedFleet.routes.length &&
    ref1.route == 5 && ref2.route == 7 && ref1 != ref2 &&
    ref2.diagnostic.length == 1 &&
    ref2.diagnostic.all fun row =>
      row.request.key == ⟨.binding 1, .part, .acquire⟩ &&
      row.request.required && !row.established && !row.admitted
  | _, _ => false

-- CA-02-B05: pure preview `Heap.Regression.report?` produces content for `connected`, yet
-- transition refusal on an 8-frame load emits no report; partial multi-transport failure emits
-- reports strictly for the entered prefix and never for failed or untaken inputs.
#guard (Heap.Regression.report? connected).isSome
#guard match startAdmitted (prepareRoute shared4Fleet (Handle.setup x) connected).1
    (fun _ => eightFrames) one with
  | .error (.insufficientBacking 0 _ 1104) => true
  | _ => false
private def partialFleet : Fleet :=
  let base : Fleet := { live := [x, x2, x3], memory := fun _ => backedMemory light }
  let (f1, _) := prepareRoute base (Handle.setup x) connected
  let (f2, _) := prepareRoute f1 (Handle.setup x2) connected
  (prepareRoute f2 (Handle.setup x3) connected).1
#guard ((startAdmitted? partialFleet (fun _ => light)
    { succeeded := [x], failed := some x2, later := [x3], multi := true }).bind
    (return? ∘ completeAdmitted)).any fun ret =>
  ret.handles.map (·.input) == [x] && ret.reports.map (·.1) == [x] &&
    ret.failed == some x2 && ret.later == [x3]

-- CA-02-B06: startup intake relying on declared provider 998 requires matching setup disclosure
-- in `r.setup` at transition and exposes that policy in the emitted startup report.
private def p998End : Heap.Ending := ⟨some false, some false⟩
private def p998Pol : Heap.Policy :=
  ⟨some .resourceExhausted, some false, some false, .immediate, .immediate, .immediate,
    p998End, p998End, p998End, some [1]⟩
private def src998 : BackingSource := ⟨998, .declaredProvider 998, p998Pol, p998Pol⟩
private def memWithProvider998 : Memory :=
  let init : Memory :=
    { backedMemory light with
      originPolicy := { staticOnly := false, declaredProviders := [998] }
      sources := [src998] }
  let reg : Region :=
    ⟨2, 16384, 256, 0, ⟨256, 256, 16, true, false, true⟩, .declaredProvider 998⟩
  (Startup.run init [.beginOp 99, .request 99 10 998,
    .returned 10 998 (.region reg), .finish 10 false]).1
private def fleetProv998 : Fleet := { live := [x], memory := fun _ => memWithProvider998 }
private def connectedWith998 : Heap.Route :=
  { connected with
    id := 8
    setup := [{ actor := .provider 998, acquisition := p998Pol, disposition := p998Pol,
                dispositionAllocates := false }] }

#guard match startAdmitted (prepareRoute fleetProv998 (Handle.setup x) connected).1
    (fun _ => light) one with
  | .error (.unreconciledSetupSource 1 0 (some 998) [6]) => true
  | _ => false
#guard ((startAdmitted? (prepareRoute fleetProv998 (Handle.setup x) connectedWith998).1
    (fun _ => light) one).bind (return? ∘ completeAdmitted)).any fun ret =>
  match ret.reports with
  | [(_, ⟨_, [rep]⟩)] =>
    rep.setup.any fun ss => ss.actor == .provider 998 && ss.acquisition == p998Pol
  | _ => false

-- CA-02-B07: fleet-level co-resident survival refuses Route B + adverse Route A in process 7
-- (naming process 7 and trigger 41) in both simultaneous orders and staggered entry, while safe
-- co-resident Route A' allows both to enter via `prepareRouteIn` with survival verified.
private def coresidentFleet (r1 r2 : Heap.Route) : Fleet :=
  let base : Fleet :=
    { live := [x, x2], memory := fun _ => backedMemory eightFrames }
  let (f1, _) := prepareRoute base (Handle.setup x) r1
  { f1 with
    prepared := (x2.setup, r2.id) :: f1.prepared
    routes := (x2.setup, r2) :: f1.routes }

#guard match startAdmitted (coresidentFleet Heap.Regression.routeA Heap.Regression.routeB)
    (fun _ => fourFrames) { succeeded := [x, x2], multi := true } with
  | .error (.survivalExposed 2 20 7 _ [.coresident 7 10 (.decode 2) (some 41)]) => true
  | _ => false
#guard match startAdmitted (coresidentFleet Heap.Regression.routeA Heap.Regression.routeB)
    (fun _ => fourFrames) { succeeded := [x2, x], multi := true } with
  | .error (.survivalExposed 2 20 7 _ [.coresident 7 10 (.decode 2) (some 41)]) => true
  | _ => false
-- Staggered entry: Route A enters first, then Route B tries to enter on the same process and is
-- refused with `.survivalExposed` naming process 7 and trigger 41.
#guard match startAdmitted (coresidentFleet Heap.Regression.routeA Heap.Regression.routeB)
    (fun _ => fourFrames) { succeeded := [x], multi := false } with
  | .ok c1 =>
    match startAdmitted c1.call.fleet (fun _ => fourFrames)
        { succeeded := [x2], multi := false } with
    | .error (.survivalExposed 2 20 7 _ [.coresident 7 10 (.decode 2) (some 41)]) => true
    | _ => false
  | .error _ => false
-- Safe co-resident Route A': `prepareRouteIn` admits Route B against `[routeASafe]`, and both
-- enter cleanly with `(claimWithCo, true)` in Route B's emitted report.
private def safeCoresidentFleet : Fleet :=
  let base : Fleet :=
    { live := [x, x2], memory := fun _ => backedMemory eightFrames }
  let (f1, _) := prepareRoute base (Handle.setup x) Heap.Regression.routeASafe
  (prepareRouteIn f1 (Handle.setup x2) Heap.Regression.routeB [Heap.Regression.routeASafe]).1

#guard ((startAdmitted? safeCoresidentFleet (fun _ => fourFrames)
    { succeeded := [x, x2], multi := true }).bind (return? ∘ completeAdmitted)).any fun ret =>
  ret.handles.length == 2 &&
  ret.reports.any fun pair =>
    pair.1 == x2 && pair.2.routes.any fun rep =>
      rep.process == 7 && rep.survival == [(Heap.Regression.claimWithCo, true)] &&
      rep.compositionExposures == [(Heap.Regression.claimWithCo, [])]
-- Optional survival claim (`required := false`): Route B passes `prepareRoute`, and at entry
-- alongside adverse Route A its emitted startup report records `(claim, false)` and the exposure.
private def optClaim : Heap.SurvivalClaim := ⟨[.binding 20, .encode 2, .decode 2], false⟩
private def routeBOpt : Heap.Route := { Heap.Regression.routeB with survival := [optClaim] }
private def fleetOpt : Fleet :=
  let base : Fleet :=
    { live := [x, x2], memory := fun _ => backedMemory eightFrames }
  let (f1, _) := prepareRoute base (Handle.setup x) Heap.Regression.routeA
  (prepareRoute f1 (Handle.setup x2) routeBOpt).1

#guard ((startAdmitted? fleetOpt (fun _ => fourFrames)
    { succeeded := [x, x2], multi := true }).bind (return? ∘ completeAdmitted)).any fun ret =>
  ret.reports.any fun pair =>
    pair.1 == x2 && pair.2.routes.any fun rep =>
      rep.process == 7 &&
      rep.survival == [(optClaim, false)] &&
      rep.compositionExposures == [(optClaim, [.coresident 7 10 (.decode 2) (some 41)])]

-- No implicit empty preparation, even following a checked refusal. An explicit route-free
-- transport still carries its relied-on provider and contract in the transport report.
#guard (startAdmitted? (prepareRoute backedFleet (Handle.setup x) unestablishedAcq).1
    (fun _ => light) one).isNone &&
  (prepareSetupOnly fleetProv998 (Handle.setup x) 7 []).2 == .invalidSources
#guard let f := (prepareSetupOnly fleetProv998 (Handle.setup x) 7 connectedWith998.setup).1
       ((startAdmitted? f (fun _ => light) one).bind (return? ∘ completeAdmitted)).any fun ret =>
         ret.handles.map (·.input) == [x] && ret.reports.any fun e =>
           e.1 == x && e.2.routes.isEmpty && e.2.setup == connectedWith998.setup

-- The same decoder remains visible when both owners use route index 10, in either entry order.
private def collision : Fleet :=
  let f := (prepareRoute shared8Fleet (Handle.setup x) Heap.Regression.routeA).1
  let r := { Heap.Regression.routeASafe with
    id := 10
    survival := [⟨[.binding 11, .decode 2], true⟩] }
  (prepareRoute f (Handle.setup x2) r).1

#guard match startAdmitted collision (fun _ => fourFrames) { succeeded := [x, x2] } with
  | .error (.survivalExposed 2 10 7 _ es) =>
    es.contains (.coresident 7 10 (.decode 2) (some 41))
  | _ => false
#guard [(x, x2), (x2, x)].all fun (first, second) =>
  (startAdmitted? collision (fun _ => fourFrames) { succeeded := [first], multi := false }).any
    fun c => (startAdmitted? (completeAdmitted c).call.fleet (fun _ => fourFrames)
      { succeeded := [second], multi := false }).isNone

-- Required recovery is admitted in the actual composition, even if the solo claim is unresolved.
#guard let r := { Heap.Regression.routeBLocal with
         survival := [⟨[.binding 21, .encode 2, .decode 2], true⟩] }
       let f := (prepareRoute shared8Fleet (Handle.setup x) Heap.Regression.routeASafe).1
       let g := (prepareRouteIn f (Handle.setup x2) r [Heap.Regression.routeASafe]).1
       !heapOk r && (startAdmitted? g (fun _ => fourFrames) { succeeded := [x, x2] }).any
         fun c => c.reports.any fun e => e.1 == x2 && e.2.routes.any fun rep =>
           rep.scopes.any fun row => row.request.key == ⟨.binding 21, .part, .recover⟩ &&
             row.request.required && row.established && row.admitted

-- R2-01 to R2-03. Request actual backing through intake, then exercise checked admission.
section NamedIntake
open Heap.Regression

private def frame : Load := { Load.zero with queued := 1 }
private def bank (acq : Heap.Policy) : BackingSource := ⟨8, .staticNonHeap, acq, calm⟩
private def supplied (src : BackingSource) : Memory :=
  let reg : Region := ⟨1, 4096, 336, 0, ⟨336, 336, 16, true, false, true⟩, src.origin⟩
  let pol : OriginPolicy := if src.origin == .staticNonHeap then {}
    else { staticOnly := false, heapSources := [src.id] }
  (Startup.run (Memory.initial frame pol [src])
    [.beginOp 1, .request 1 10 src.id, .returned 10 src.id (.region reg), .finish 10 false,
     .place ⟨1, 1, 4096, 256, 16, .queuedFrame⟩, .initialize 1, .beginOp 2,
     .place ⟨2, 1, 4352, 72, 16, .tableHeader⟩, .initialize 2]).1

private def single (m : Memory) : Fleet := (register { live := [], memory := fun _ => m } x).1
private def enter (f : Fleet) (plan : Plan := one) : Option AdmittedReturn :=
  (startAdmitted? f (fun _ => frame) plan).bind (return? ∘ completeAdmitted)
private def via (m : Memory) (r : Heap.Route) : Option AdmittedReturn :=
  enter (prepareRoute (single m) (Handle.setup x) r).1
private def cite (p : Heap.Policy) : Heap.SetupSite :=
  { actor := .source 8, acquisition := p, disposition := calm }

-- C1 and C10. A real named grant is not anonymous. A bare caller placement still succeeds.
#guard let m := supplied (bank terminating)
       m.history.any (fun rec => rec.provider == 8 && rec.outcome == .linked 1 &&
         rec.contract == some (bank terminating)) && reachable m 1 && reachable m 2 &&
         match startAdmitted (prepareRoute (single m) (Handle.setup x) connected).1
             (fun _ => frame) one with
         | .error (.unreconciledSetupSource 1 0 (some 8) [6]) => true
         | _ => false
#guard let f := single (supplied (bank terminating))
       let (g, res) := prepareSetupOnly f (Handle.setup x) 7 []
       res == .invalidSources && (enter g).isNone &&
       (enter (prepareSetupOnly f (Handle.setup x) 7 [cite terminating]).1).any fun ret =>
         ret.handles.map (·.input) == [x] && ret.reports.any fun e =>
           e.2.setup == [cite terminating] && e.2.routes.isEmpty
#guard let m := supplied (bank calm)
       (enter (single m)).isNone && (via m { connected with declared := none }).isNone &&
       (via m { connected with setup := [cite calm] }).isSome &&
       (via (backedMemory frame) connected).isSome

-- C2. A truthful disclosure without a stronger demand reports the adverse contract.
private def promise : Heap.Route := { connected with
  setup := [cite calm]
  guarantees := [⟨.source 8, .startup, .recover, true, some 9⟩]
  survival := [⟨[.binding 1, .encode 2, .source 8], true⟩] }

#guard let m := supplied (bank terminating)
       heapOk promise && (via m promise).isNone &&
         (via m { promise with setup := [cite terminating] }).isNone &&
         (via m { connected with setup := [cite terminating, cite calm] }).isNone &&
         (via m { connected with
           setup := [{ cite terminating with disposition := terminating }] }).isNone &&
         (via m { connected with setup := [cite terminating] }).any fun ret =>
           ret.reports.any fun e => e.2.setup == [cite terminating] &&
             e.2.routes.any (fun r => r.setup == [cite terminating])
#guard (via (supplied (bank calm)) promise).any fun ret =>
  ret.reports.any fun e => e.2.routes.any fun r =>
    r.survival.map (·.2) == [true] && r.scopes.any fun row =>
      row.request.key == ⟨.source 8, .startup, .recover⟩ &&
        row.request.required && row.established && row.admitted

-- Even reliance without a linked grant is reported from the instant of selection.
#guard let init := { backedMemory frame with sources := [bank terminating] }
       let pending := (Startup.run init [.beginOp 77, .request 77 10 8]).1
       let denied := advance pending (.returned 10 8 (.refusal ⟨.resourceExhausted, by decide⟩))
       [pending, denied, advance pending (.finish 10 true), advance denied (.finish 10 false)].all
         fun m => !(reliance m).isEmpty && (via m connected).isNone &&
           (via m promise).isNone && (via m { connected with setup := [cite terminating] }).isSome

-- C6. The real setup-only owner participates in process 7, including on staggered entry.
private def peerBank (actual stated : Heap.Policy) : Fleet :=
  let a : Fleet := { live := [], memory := fun m =>
    if m == 0 then supplied (bank actual) else backedMemory frame }
  let b := (register (register a x).1 x3).1
  let c := (prepareSetupOnly b (Handle.setup x) 7 [cite stated]).1
  let claim := { routeBLocal with survival := [⟨[.binding 21, .encode 2, .source 8], true⟩] }
  (prepareRouteIn c (Handle.setup x3) claim [⟨7, none, [], [cite calm]⟩]).1

#guard [[x, x3], [x3, x]].all fun xs =>
  (enter (peerBank terminating calm) { succeeded := xs }).isNone &&
  (enter (peerBank terminating terminating) { succeeded := xs }).isNone &&
  (enter (peerBank calm calm) { succeeded := xs }).isSome
#guard (startAdmitted? (peerBank terminating terminating) (fun _ => frame) one).any fun c =>
  match startAdmitted c.call.fleet (fun _ => frame) { succeeded := [x3] } with
  | .error (.survivalExposed 3 21 7 _ [.setup (.source 8)]) => true
  | _ => false
#guard (startAdmitted? (peerBank calm calm) (fun _ => frame) one).any fun c =>
  let f := c.call.fleet
  let g := { f with memory := fun n =>
    if n == 0 then supplied (bank terminating) else f.memory n }
  match startAdmitted g (fun _ => frame) { succeeded := [x3] } with
  | .error (.unreconciledSetupSource 1 0 (some 8) []) => true
  | _ => false

-- C3, C4 and C9. Require the precise cause and diagnostic on a matched heap grant.
private def keyed (s : Heap.SetupSite) (prop : Heap.Guarantee) : Bool :=
  let m := supplied ⟨5, .heapSource 5, calm, s.disposition⟩
  let q : Heap.Requirement := ⟨.source 5, .startup, prop, true, some 2⟩
  let r := { connected with setup := [s], guarantees := [q] }
  m.history.any (fun rec => rec.provider == 5 && rec.outcome == .linked 1) &&
  sufficient m frame && sourcesMatch m [s] && (via m connected).isNone &&
  match prepareRoute (single m) (Handle.setup x) r with
  | (g, .refused ref) =>
    ref.route == r.id && ref.issues == [⟨r.id, some q.actor, .conflict q.key⟩] &&
    ref.diagnostic.map (fun row =>
      (row.request.key, row.request.required, row.established, row.admitted)) ==
        [(q.key, true, false, false)] && (enter g).isNone
  | _ => false

#guard keyed { badCleanupSite with disposition :=
         { calm with acquisition := .waits (some 71) (some true) } } .acquire
#guard keyed { badCleanupSite with
         disposition := calm
         dispositionPaths := [⟨termStep, .allocation⟩] } .cleanup &&
       keyed badCleanupSite .cleanup && keyed badCleanupSite .recover

end NamedIntake

namespace DirectTeardown

open Heap.Regression

private def wait71 : Heap.Policy := { calm with acquisition := .waits (some 71) none }
private def adverse : Heap.Policy := { wait71 with processLoss := some true }
private def op (p : Heap.Policy) : Heap.Path := ⟨41, 17, 8, 27, p⟩
private def demand (g : Heap.Guarantee) (sc : Heap.CoverageScope := .part) : Heap.Requirement :=
  ⟨.decode 2, sc, g, true, some 83⟩
private def both := [demand .acquire, demand .recover]
private def unlisted (p : Heap.Policy) : Heap.Entry :=
  { quiet with teardown := .code p, teardownAllocates := true }
private def ordinary (p : Heap.Policy) : Heap.Entry :=
  { unlisted p with
    paths := [Heap.Regression.step],
    declaration := { stated := some .class3SerializedAllocation,
                     domains := [(12, 4)], paths := [Heap.Regression.step] } }
private def direct (p : Heap.Policy) (alsoOrdinary := true) : Heap.Entry :=
  let paths := if alsoOrdinary then [Heap.Regression.step] else []
  let ops := paths ++ [op p]
  { unlisted p with
    paths, teardownPaths := [op p],
    declaration := { stated := some .class3SerializedAllocation,
                     domains := ops.map (fun t => (t.allocator, t.domain)), paths := ops } }
private def usingDecoder (e : Heap.Entry) (qs : List Heap.Requirement := []) : Heap.Route :=
  { returnRoute qs with wires := [⟨2, quiet, e, false, true⟩] }
private def asQuiet (e : Heap.Entry) : Heap.Route :=
  { routeASafe with wires := [⟨2, quiet, e, false, true⟩] }
private def registered : Fleet :=
  (register { live := [], memory := fun _ => backedMemory light } x).1
private def finish (f : Fleet) : Option AdmittedReturn :=
  (startAdmitted? f (fun _ => light) one).bind (return? ∘ completeAdmitted)
private def checked (r : Heap.Route) : Option AdmittedReturn :=
  finish (prepareRoute registered (Handle.setup x) r).1
private def rejected (r : Heap.Route) (keys : List Heap.ScopeKey) : Bool :=
  match prepareRoute registered (Handle.setup x) r with
  | (f, .refused ref) =>
    ref.route == r.id && ref.diagnostic.map (fun row =>
      (row.request.key, row.request.required, row.established, row.admitted)) ==
        keys.map (fun k => (k, true, false, false)) && (finish f).isNone
  | _ => false

/-- The original missing record and the fully declared adverse allocator both fail.
With complete records the two conflicts alone prevent return. -/
theorem direct_refusal :
    (let r := usingDecoder (direct adverse) both
     let keys := both.map Heap.Requirement.key
     rejected (usingDecoder (ordinary adverse) both) keys &&
     rejected r keys && Heap.issues r .eachPart ==
       keys.map (fun k => ⟨r.id, some k.actor, .conflict k⟩)) = true := by decide +kernel

/-- Missing operations cannot enter even without a requested guarantee, including on
native routes. Supplying the path also rules out the old Class 1 declaration. -/
theorem class_refusal :
    (let missing := asQuiet (unlisted adverse)
     let wrong := asQuiet { unlisted adverse with teardownPaths := [op adverse] }
     let native := { usingDecoder (direct calm false) with native := true }
     (checked missing).isNone && (checked { missing with native := true }).isNone &&
     (checked wrong).isNone && (checked native).isNone &&
     Heap.issues native .eachPart == [⟨30, some (.decode 2), .nativeAllocation⟩]) = true := by
  decide +kernel

/-- Complete direct allocation can be the only source of whole-part acquisition and
recovery evidence. It survives checked return and appears under the decoder identity. -/
theorem direct_success :
    ((checked (usingDecoder (direct calm false) both)).any fun ret =>
      ret.handles.map (·.input) == [x] && ret.reports.any fun entry =>
        entry.2.routes.any fun rep =>
          rep.level == .class3SerializedAllocation && rep.wireAllocates &&
          rep.allocating == [.decode 2] && rep.exposure.isEmpty &&
          rep.failures == [(.decode 2, op calm)] && both.all fun q =>
            rep.scopes.any fun row => row.request.key == q.key && row.request.required &&
              row.established && row.admitted) = true := by decide +kernel

#guard (checked (usingDecoder (direct calm) both)).isSome
#guard rejected (usingDecoder (direct wait71) both) [(demand .acquire).key] &&
  rejected (usingDecoder (direct terminating) both) [(demand .recover).key]
#guard [{ calm with processLoss := none }, { calm with abnormalLoss := none },
        { calm with abnormalLoss := some true }, { calm with exhaustion := none },
        { calm with exhaustion := some .ok }].all fun p =>
  rejected (usingDecoder (direct p) both) [(demand .recover).key]
#guard rejected (usingDecoder (direct { calm with acquisition := .silent }) both)
    [(demand .acquire).key] &&
  rejected (usingDecoder (direct adverse) [demand .cleanup]) [(demand .cleanup).key] &&
  (checked (usingDecoder (direct { calm with exhaustion := none }) [demand .cleanup])).isSome
#guard let byId := fun id => [demand .acquire (.trigger id), demand .recover (.trigger id)]
       (checked (usingDecoder (direct adverse) (byId 31))).isSome &&
       rejected (usingDecoder (direct adverse) (byId 41)) ((byId 41).map Heap.Requirement.key)
#guard (checked (asQuiet { unlisted adverse with teardownAllocates := false })).isSome &&
  (checked (usingDecoder { ordinary adverse with teardownAllocates := false } both)).isSome &&
  (checked (asQuiet quiet)).isNone && (checked routeASafe).isSome
#guard (checked (usingDecoder { direct calm with teardown := .code adverse })).isNone &&
  (checked (usingDecoder { direct adverse with teardownAllocates := false })).isNone &&
  (checked (usingDecoder { direct calm with teardown := .absent })).isNone &&
  (checked (usingDecoder { direct calm with teardownPaths := [] })).isNone
#guard let e := direct calm
       let extra := { op calm with trigger := 42 }
       let paths := e.declaration.paths ++ [extra]
       let two := { e with teardownPaths := [op calm, extra] }
       let honest := { two with declaration := { e.declaration with
         paths, domains := [(12, 4), (17, 8), (17, 8)] } }
       (checked (usingDecoder two both)).isNone &&
         (checked (usingDecoder honest both)).isSome &&
         (checked (usingDecoder { honest with
           teardownPaths := [op calm, { extra with policy := adverse }] } both)).isNone

-- A safe direct record never masks a bad transitive or independent allocation.
#guard [true, false].all fun nested =>
  [Heap.SetupOp.allocation, .both].all fun tag =>
    let e := direct calm
    let dep : Heap.SetupPath := ⟨{ op adverse with trigger := 45 }, tag⟩
    let dec := { e with
      endings := if nested then [dep] else []
      independentEndings := if nested then [] else [dep]
      declaration := { e.declaration with
        paths := e.declaration.paths ++ [dep.toPath]
        domains := [(12, 4), (17, 8), (17, 8)] } }
    (checked (usingDecoder dec)).isSome &&
      rejected (usingDecoder dec both) (both.map Heap.Requirement.key) &&
      rejected (usingDecoder dec [demand .cleanup]) [(demand .cleanup).key] &&
      (checked (usingDecoder dec [demand .acquire (.trigger 41)])).isSome
-- The same trigger can reach more than one operation. None can hide behind the first.
#guard let path := { op adverse with trigger := 31 }
       let e := { direct adverse with
         teardownPaths := [path]
         declaration := { (direct adverse).declaration with
           paths := [Heap.Regression.step, path] } }
       let qs := [demand .acquire (.trigger 31), demand .recover (.trigger 31)]
       (checked (usingDecoder e)).isSome &&
         rejected (usingDecoder e qs) (qs.map Heap.Requirement.key)
#guard let missing := ordinary calm
       let r := usingDecoder missing both
       rejected r (both.map Heap.Requirement.key) &&
         (Heap.issues r .eachPart).contains ⟨r.id, some (.decode 2), .policy⟩

private def permitted (e : Heap.Entry) (p : Option Heap.Permit) (sh : Option Heap.Shared) :
    Heap.Route :=
  let dec := { e with middleware := some Heap.peers
                      declaration := { e.declaration with
                        stated := some .class2PermittedMiddleware, permit := p, shared := sh } }
  { connected with id := 1, wires := [⟨2, quiet, dec, false, true⟩]
                   declared := some .class2PermittedMiddleware, allocating := [.decode 2] }
private def fullScope : Heap.Scope :=
  { scUnusedDec with paths := [Heap.Regression.step, op adverse] }
private def completePermit : Heap.Permit := { validUnusedDec with scope := fullScope }

/-- A permit for the ordinary path alone cannot cover a direct operation. -/
theorem permit_refusal :
    Heap.covered 1 ⟨.decode 2, true, { direct adverse with
      middleware := some Heap.peers,
      declaration := { (direct adverse).declaration with
        stated := some .class2PermittedMiddleware, permit := some validUnusedDec } }⟩ = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  change (true && (Heap.matchesScope fullScope validUnusedDec || false)) = true at h
  simp only [Bool.true_and, Bool.or_false] at h
  have eq := (Heap.exact_identity _ _ h).1
  have lengths : 1 = 2 := congrArg (fun sc => sc.paths.length) eq
  contradiction

#guard (checked (permitted (ordinary adverse) (some validUnusedDec) none)).isNone &&
  (checked (permitted (direct adverse) (some validUnusedDec) none)).isNone &&
  Heap.issues (permitted (direct adverse) (some validUnusedDec) none) .eachPart ==
    [⟨1, some (.decode 2), .permit⟩]
#guard let shared := { soloB with members := [fullScope] }
       let short := { shared with members := [scUnusedDec] }
       (checked (permitted (direct adverse) none (some shared))).isSome &&
       (checked (permitted (direct adverse) none (some short))).isNone &&
       (checked (permitted (direct adverse) (some completePermit) (some short))).isNone
#guard let r := permitted (direct adverse) (some completePermit) none
       (checked r).any fun ret => ret.handles.map (·.input) == [x] &&
         ret.reports.any fun entry => entry.2.routes.any fun rep =>
           rep.level == .class2PermittedMiddleware && rep.wireAllocates &&
           rep.allocating == [.decode 2] && rep.permits.length == 1 &&
           rep.exposure == [(.decode 2, op adverse)] &&
           rep.failures == [(.decode 2, Heap.Regression.step), (.decode 2, op adverse)] &&
           rep.sites.any fun s => s.used && s.actor == .decode 2 &&
             Heap.reached s.entry == fullScope.contracts
#guard let changed := fun (path : Heap.Path) => { completePermit with scope := { fullScope with
         paths := [Heap.Regression.step, path] } }
       let a := op adverse
       [{ a with allocator := 16 }, { a with domain := 9 }, { a with contract := 22 },
        { a with trigger := 31 }, { a with policy := calm }].all fun path =>
         (checked (permitted (direct adverse) (some (changed path)) none)).isNone

namespace Scoped

private def req (g : Heap.Guarantee) (scope : Heap.CoverageScope) : Heap.Requirement :=
  ⟨.decode 2, scope, g, true, some 97⟩
private def allocations (scope : Heap.CoverageScope) := [req .acquire scope, req .recover scope]
private def endings (scope : Heap.CoverageScope) := [req .cleanup scope, req .release scope]
private def routeFor (e : Heap.Entry) : Heap.Route :=
  let cls := Heap.actual e
  { routeASafe with
    wires := [⟨2, quiet, e, false, true⟩], declared := some cls,
    allocating := if cls == .class1NoHeap then [] else [.decode 2] }
private def observed (e : Heap.Entry) : Heap.Route :=
  { routeFor e with mechanisms := Heap.allGuarantees.map fun g => ⟨.decode 2, g, 97⟩ }
private def rows (r : Heap.Route) (qs : List Heap.Requirement) (required : Bool) : Bool :=
  (checked r).any fun ret => ret.handles.map (·.input) == [x] && ret.reports.any fun pair =>
    pair.2.routes.any fun rep => rep.route == r.id && qs.all fun q =>
      rep.scopes.any fun row => row.request.key == q.key && row.request.required == required &&
        row.established && row.admitted == required
private def first (p : Heap.Policy) : Heap.Path := ⟨51, 77, 91, 99, p⟩
private def last (p : Heap.Policy) : Heap.Path := ⟨31, 34, 39, 46, p⟩
private def bad : Heap.Policy := { terminating with acquisition := .waits (some 71) (some false) }
private def scope (tag : Heap.SetupOp) : Heap.Scope :=
  { scUnusedDec with paths := [first calm, ⟨last bad, tag⟩] }
private def license (tag : Heap.SetupOp) := { validUnusedDec with scope := scope tag }
private def combined (tag : Heap.SetupOp) : Heap.Entry :=
  { quiet with
    teardown := .code calm, teardownAllocates := true,
    teardownPaths := [first calm], endings := [⟨last bad, tag⟩], middleware := some Heap.peers,
    declaration := { stated := some .class2PermittedMiddleware, paths := [first calm, last bad],
                     domains := [(77, 91), (34, 39)], permit := some (license tag) } }
private def combinedRoute (tag : Heap.SetupOp) : Heap.Route :=
  { routeFor (combined tag) with id := 1, guarantees := allocations .part }
private def checkedScope (tag : Heap.SetupOp) : Heap.Scope :=
  Heap.siteScope 1 ⟨.decode 2, true, combined tag⟩ Heap.peers
private def attempt : Heap.Request :=
  ⟨8, 9, last bad, .active 3, [73], ⟨(34, 39), 1, true, true, false⟩, 4⟩

/-- R4-01. Identical contracts yield different scopes. The exact allocator is callable,
but only a deployment admitting acquisition grants authority or needs both checks. -/
theorem ending_authority :
    (checkedScope .ending).contracts = (checkedScope .both).contracts ∧
    checkedScope .ending ≠ checkedScope .both ∧ Heap.callable attempt ∧
    Heap.authorized (checkedScope .ending) attempt = false ∧
    Heap.authorized (checkedScope .both) attempt ∧
    Heap.conflicts (combinedRoute .ending) = [] ∧
    Heap.conflicts (combinedRoute .both) = (allocations .part).map Heap.Requirement.key := by
  decide +kernel

/-- R4-01. Even from the exact initialized book, reserve cannot grant ticket 9 or byte 73.
A local rejection neither dispatches to the provider nor consumes an operation. -/
theorem ending_no_grant (b : Heap.Book (checkedScope .ending) (license .ending))
    (fresh : Heap.duplicate b attempt = false) (openOp : b.operations.closed attempt = false)
    (result : Option RefusalCode) :
    Heap.step b (.reserve attempt result) = (b, .refused .outside) := by
  simp [Heap.step, Heap.check, fresh, openOp, ending_authority.2.2.2.1]

-- Use the actual report and permit. Keep both disclosures, even for an ending-only path.
#guard rows (combinedRoute .ending) (allocations .part) true &&
  (checked (combinedRoute .ending)).any fun ret =>
    ret.reports.any fun pair => pair.2.routes.any fun rep =>
      rep.exposure == [(.decode 2, last bad)] &&
      rep.failures == [(.decode 2, first calm), (.decode 2, last bad)] &&
      rep.sites.any fun s => s.used && s.actor == .decode 2 &&
        s.entry.declaration.permit.any fun p => s.entry.middleware.any fun cfg =>
          let sc := Heap.siteScope rep.route s cfg
          sc == checkedScope .ending && sc.canEnd attempt.path && !sc.canAllocate attempt.path &&
            (Heap.run? sc p [.reserve attempt none]).any fun b =>
              b.held.isEmpty && b.operations.granted.isEmpty && b.next == 0 &&
              (Heap.step b (.reserve attempt none)).2 == .refused .outside

-- Direct and shared records have to name the right action, even in the safe direction.
#guard [false, true].all fun shared =>
  let test := fun tag recorded =>
    let e := combined tag
    let sh := { soloB with members := [scope recorded] }
    let d := { e.declaration with
      permit := if shared then none else some (license recorded)
      shared := if shared then some sh else none }
    { routeFor { e with declaration := d } with id := 1 }
  (checked (test .ending .ending)).isSome && (checked (test .both .both)).isSome &&
    (checked (test .ending .both)).isNone && (checked (test .both .ending)).isNone &&
    rejected { test .both .both with guarantees := allocations .part }
      ((allocations .part).map Heap.Requirement.key)

-- An allocation-only operation cannot dispatch release. The separate matching ending allows it.
-- The release is real, on a charged ticket, without promoting any ending to an acquisition.
#guard [false, true].all fun withEnding =>
  let ops : List Heap.SetupPath := [⟨last calm, .allocation⟩] ++
    if withEnding then [⟨last calm, .ending⟩] else []
  let sc := { scUnusedDec with paths := ops }
  let r := { attempt with path := last calm }
  (Heap.run? sc { validUnusedDec with scope := sc } [.reserve r none]).any fun b =>
    b.held.head?.any fun t => (b.hold? 4 t).any fun h =>
      let release := Heap.step b (.release t)
      let deferred := Heap.step b (.defer t)
      let a : Heap.Attempt := ⟨10, 4, 0, r.call, .release⟩
      let resize := { a with action := Heap.Action.resize 2 true }
      let wrong := { h with ticket := { t with scope := checkedScope .ending, request := attempt } }
      !Heap.mayCall wrong resize && Heap.mayCall h resize &&
        Heap.mayCall h a == withEnding && release.1.held.isEmpty == withEnding &&
        (release.2 == .released) == withEnding && (deferred.2 == .deferred) == withEnding

private def nonalloc (p : Heap.Policy) : Heap.Entry :=
  { quiet with teardown := .code p, teardownAllocates := false }

/-- R4-02. Reviewed code that only ends a decoded value supplies real whole-part ending
evidence. Neither reporting nor admission invents a heap path, trigger or allocation. -/
theorem nonallocating_rows :
    (let e := nonalloc calm
     let r := observed e
     let qs := endings .part
     Heap.actual e == .class1NoHeap && Heap.reached e == [] &&
       Heap.runtimeScopes ⟨.decode 2, true, e⟩ == [.part, .decoded] &&
       rows r (qs ++ endings .decoded) false &&
       rows { r with guarantees := qs } qs true &&
       rows { r with guarantees := endings .decoded } (endings .decoded) true &&
       (allocations .part ++ allocations .decoded).all fun q =>
         !Heap.keyEstablished r q.key) = true := by decide +kernel

-- Explicit absence proves only decoded ending rows. Unknown code and missing mechanisms
-- cannot supply the new part rows. A service must be valid and cannot establish cleanup.
#guard let absent := observed { quiet with teardown := .absent }
       let unknown := observed { quiet with teardownAllocates := false }
       let plain := routeFor (nonalloc calm)
       let qs := endings .part
       let missing := qs.map fun q => { q with mechanism := none }
       rows absent (endings .decoded) false &&
         (qs ++ allocations .decoded).all (fun q => !Heap.keyEstablished absent q.key) &&
         (qs ++ endings .decoded).all (fun q =>
           !Heap.keyEstablished unknown q.key && !Heap.keyEstablished plain q.key) &&
         rejected { plain with guarantees := missing } (qs.map Heap.Requirement.key)
#guard let wait := nonalloc { calm with release := .waits (some 122) none }
       let die := nonalloc { calm with cleanup := ⟨some true, some true⟩ }
       let qs := endings .part
       let run := fun e => { routeFor e with guarantees := qs }
       let svc := isolated 97
       rejected (run wait) [(req .release .part).key] &&
         rejected (run { wait with service := some { svc with isolated := [] } })
           [(req .release .part).key] &&
         rejected (run { die with service := some svc }) [(req .cleanup .part).key] &&
         rows (run { wait with service := some svc }) qs true

private def two (p : Heap.Policy) : Heap.Entry :=
  { quiet with
    teardown := .code p, teardownAllocates := true, teardownPaths := [first p, last p],
    declaration := { stated := some .class3SerializedAllocation, paths := [first p, last p],
                     domains := [(77, 91), (34, 39)] } }
private def exact (e : Heap.Entry) (sc : Heap.CoverageScope) : Heap.Route :=
  { routeFor e with scopedMechanisms := (allocations sc).map fun q =>
      ⟨q.actor, q.scope, q.property, 97⟩ }

/-- R4-03. Two verified direct destructor allocations establish acquisition and recovery
at decoded scope. Exact decoded evidence does not establish the broader rows. -/
theorem decoded_rows :
    (let e := two calm
     let obs := observed e
     let localOnly := exact e .decoded
     let qs := allocations .decoded
     let all := allocations .part ++ endings .decoded ++ qs
     rows obs all false && rows { obs with guarantees := all } all true &&
       rows localOnly qs false && rows { localOnly with guarantees := qs } qs true &&
       (allocations .part).all (fun q => !Heap.keyEstablished localOnly q.key) &&
       qs.all fun q => !Heap.keyEstablished (exact e (.trigger 51)) q.key &&
         !Heap.keyEstablished (routeFor e) q.key) = true := by decide +kernel

-- A nonallocating destructor can call an allocating dependency. Its own acquisition
-- policy is irrelevant in this case. An ordinary path or independent return cannot help.
private def nested (p : Heap.Policy) (tag : Heap.SetupOp) : Heap.Entry :=
  { nonalloc bad with
    endings := [⟨last p, tag⟩]
    declaration := { stated := some .class3SerializedAllocation, paths := [last p],
                     domains := [(34, 39)] } }
private def rejectDecoded (e : Heap.Entry) (failed : List Heap.Requirement) : Bool :=
  let r := { exact e .decoded with guarantees := allocations .decoded }
  rejected r (failed.map Heap.Requirement.key) &&
    Heap.issues r .eachPart == failed.map fun q => ⟨r.id, some q.actor, .conflict q.key⟩

/-- Each adverse allocator defeats its own decoded row. Direct, nested allocation-only
and mixed dependencies all receive the same check. -/
theorem decoded_refusals :
    (let test := fun p failed => rejectDecoded (two p) failed &&
       rejectDecoded (nested p .allocation) failed && rejectDecoded (nested p .both) failed
     test bad (allocations .decoded) &&
       [wait71, { calm with acquisition := .silent }].all
         (fun p => test p [req .acquire .decoded]) &&
       [terminating, { calm with abnormalLoss := some true }, { calm with abnormalLoss := none },
        { calm with processLoss := none }, { calm with exhaustion := none },
        { calm with exhaustion := some .ok }].all fun p =>
          test p [req .recover .decoded]) = true := by decide +kernel

#guard let qs := allocations .decoded
       let pure := nested calm .ending
       let independent := { pure with endings := [], independentEndings := [last calm] }
       let ordinaryOnly := { pure with endings := [], paths := [last calm] }
       rejectDecoded pure qs && rejectDecoded independent qs && rejectDecoded ordinaryOnly qs &&
         [Heap.SetupOp.allocation, .both].all fun tag =>
           let e := nested calm tag
           rows (observed e) (allocations .part ++ qs) false &&
             rows { exact e .decoded with guarantees := qs } qs true
#guard let e := nested calm .allocation
       let d := { e with
         paths := [first bad]
         independentEndings := [⟨last bad, .both⟩]
         declaration := { e.declaration with
           paths := [first bad, last calm, last bad], domains := [(77, 91), (34, 39), (34, 39)] } }
       let qs := allocations .decoded
       rows { observed d with guarantees := qs } qs true &&
         rejected { observed d with guarantees := allocations .part }
           ((allocations .part).map Heap.Requirement.key)
#guard let e := two calm
       let qs := allocations .decoded
       let missing := qs.map fun q => { q with mechanism := none }
       let keys := qs.map Heap.Requirement.key
       rejected { routeFor e with guarantees := missing } keys &&
         rejected { exact e (.trigger 31) with guarantees := missing } keys &&
         rows { exact e .decoded with guarantees := missing } qs true

namespace Triggers

private def grant : Heap.Request :=
  ⟨8, 9, first calm, .active 3, [73], ⟨(77, 91), 1, true, true, false⟩, 4⟩
private def ending : Heap.Path := { first calm with trigger := 31 }
private def bookScope (op : Heap.SetupPath) : Heap.Scope :=
  { scUnusedDec with paths := [⟨first calm, .allocation⟩, op] }
private def split := bookScope ⟨ending, .ending⟩
private def permit := { validUnusedDec with scope := split }
private def decoder : Heap.Entry :=
  { nonalloc calm with
    endings := split.paths, middleware := some Heap.peers
    declaration := { stated := some .class2PermittedMiddleware, paths := [first calm, ending],
                     domains := [(77, 91), (77, 91)], permit := some permit } }
private def route : Heap.Route :=
  { routeFor decoder with id := 1, guarantees := endings .decoded ++ allocations .decoded }

private theorem licensed : Heap.matchesScope split permit := by
  have ids : "dec-ok".trimAscii.isEmpty = false ∧ "middleware".trimAscii.isEmpty = false ∧
      "1.0.2".trimAscii.isEmpty = false ∧ "eight-peers".trimAscii.isEmpty = false := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      rw [String.trimAscii, String.Slice.trimAscii, String.Slice.trimAsciiEnd,
        String.Slice.trimAsciiStart, String.Slice.dropWhile_eq_self (by decide +kernel),
        String.Slice.dropEndWhile_eq_self (by decide +kernel)] <;> decide +kernel
  unfold Heap.matchesScope
  dsimp only [permit, validUnusedDec, split, bookScope, scUnusedDec, Heap.peers]
  rw [ids.1, ids.2.1, ids.2.2.1, ids.2.2.2]
  decide +kernel

/-- R5-01. The separate allocation and ending are checked in one Class 2 permit. -/
theorem splitPrepared : Heap.issues route .eachPart = [] := by
  let s : Heap.Site := ⟨.decode 2, true, decoder⟩
  have a : Heap.attachmentsValid 1 s = true := by
    change (true && true && (Heap.matchesScope split permit && true)) = true
    rw [licensed]
    rfl
  have b : Heap.covered 1 s = true := by
    change (true && (Heap.matchesScope split permit || false)) = true
    rw [licensed]
    rfl
  have clean : Heap.faults route.id route.native .eachPart s = [] := by
    change Heap.faults 1 false .eachPart s = []
    unfold Heap.faults
    rw [a, b]
    rfl
  have inv : Heap.inventory route =
      [⟨.binding 11, true, quiet⟩, ⟨.encode 2, false, quiet⟩, s] := rfl
  simp only [Heap.issues, Heap.issuesIn, inv, List.flatMap_cons, clean]
  rfl

/-- The report actually admits the requested release guarantee. -/
theorem splitEndingAdmitted :
    let row := Heap.statusRow route (req .release .decoded).key
    row ∈ (Heap.startupReport route ⟨splitPrepared⟩).scopes ∧ row.request.required ∧
      row.established ∧ row.admitted :=
  Heap.required_admitted ⟨splitPrepared⟩ (req .release .decoded)
    (by simp [route, endings]) rfl

private def call (t : Heap.Ticket) : Heap.EndingCall := ⟨⟨t, ending⟩, 10, 4, 0, grant.call⟩

private def lifecycle {s : Heap.Scope} {p : Heap.Permit} (b : Heap.Book s p) : Bool :=
  b.held.head?.any fun t => (b.hold? 4 t).any fun h =>
    let c := call t
    let now := Heap.step b (.release t (some c))
    let later := Heap.step b (.defer t (some c))
    let done := Heap.step later.1 (.finish t)
    let out := Heap.operateIn b h c.attempt none
    let closed := fun (l : Heap.Book s p) =>
      l.held.isEmpty && l.pending.isEmpty && (l.record? t).any fun r => r.released && r.ticket == t
    t.request == grant && h.contents == [73] && t.request.path.trigger == 51 &&
      c.target.path.trigger == 31 && now.2 == .released && closed now.1 &&
      later.2 == .deferred && later.1.pending == [t] && later.1.held == [t] &&
      (Heap.operateIn later.1 h c.attempt none).2.2 == some .invalidTicket &&
      done.2 == .released && closed done.1 &&
      (Heap.step done.1 (.finish t)).2 == .refused .invalidTicket &&
      out.2.2.isNone && out.2.1.ticket == t && out.2.1.released && closed out.1

/-- Immediate, deferred and checked dispositions each release the original grant exactly once. -/
theorem splitLedger : (Heap.run? split permit [.reserve grant none]).any lifecycle := by
  unfold Heap.run? Heap.initial?
  rw [dite_eq_left licensed]
  decide +kernel

-- Obtain both inputs from the checked report and exercise the same three branches.
#guard rows route route.guarantees true && (checked route).any fun ret =>
  ret.reports.any fun pair => pair.2.routes.any fun rep =>
    rep.sites.any fun s => s.used && s.actor == .decode 2 &&
      s.entry.declaration.permit.any fun p => s.entry.middleware.any fun cfg =>
        let sc := Heap.siteScope rep.route s cfg
        sc == split && p == permit && (Heap.run? sc p [.reserve grant none]).any lifecycle

private def denied {s : Heap.Scope} {p : Heap.Permit} (b : Heap.Book s p) (h : Heap.Hold)
    (c : Heap.EndingCall) : Bool :=
  let immediate := Heap.step b (.release h.ticket (some c))
  let later := Heap.step b (.defer h.ticket (some c))
  let out := Heap.operateIn b h c.attempt none
  immediate.2 == .refused .precheck && later.2 == .refused .precheck &&
    immediate.1.held == [h.ticket] && later.1.pending.isEmpty &&
    out.2.2 == some .precheck && out.1.hold? 4 h.ticket == some h

/-- A distinct ending requires a real link. No implicit search, stale call, cross-charge
substitution or use of the retirement-only path for acquisition or resize. -/
theorem splitRefusals :
    ((Heap.run? split permit [.reserve grant none]).any fun b =>
      b.held.head?.any fun t => (b.hold? 4 t).any fun h =>
        let c := call t
        let wrong := { t with generation := t.generation + 1 }
        let r := { grant with path := ending, object := .active 4, operation := 11 }
        let pure := { h with ticket := { t with request := r } }
        (Heap.step b (.release t)).2 == .refused .precheck &&
          (Heap.step b (.defer t)).2 == .refused .precheck &&
          (Heap.step b (.reserve r none)).2 == .refused .outside &&
          !Heap.mayCall pure { c.attempt with action := .resize 1 true } &&
          [{ c with target := ⟨wrong, ending⟩ }, { c with target := ⟨t, first calm⟩ },
           { c with target := ⟨t, { ending with trigger := 32 }⟩ },
           { c with target := ⟨t, { ending with policy := bad }⟩ },
           { c with caller := 5 }, { c with revision := 1 },
           { c with evidence := { grant.call with context := 9 } },
           { c with evidence := { grant.call with selected := (78, 91) } },
           { c with evidence := { grant.call with conditionsSupported := false } },
           { c with evidence := { grant.call with prechecked := false } }].all (denied b h)) := by
  unfold Heap.run? Heap.initial?
  rw [dite_eq_left licensed]
  decide +kernel

-- Even an exactly listed operation cannot change the supplier, domain or contract.
#guard [{ ending with allocator := 78 }, { ending with domain := 92 },
        { ending with contract := 100 }, { ending with policy := { calm with contexts := none } },
        { ending with policy := { calm with release := .unsupported } }].all fun path =>
  let sc := bookScope ⟨path, .ending⟩
  sc.canEnd path && (Heap.run? sc { permit with scope := sc } [.reserve grant none]).any fun b =>
    b.held.head?.any fun t => (b.hold? 4 t).any fun h =>
      denied b h { call t with target := ⟨t, path⟩ }

-- Check the retirement policy only for deferral. Denial spends just the checked attempt.
#guard let path := { ending with policy := { calm with retirement := .unsupported } }
       let sc := bookScope ⟨path, .ending⟩
       (Heap.run? sc { permit with scope := sc } [.reserve grant none]).any fun b =>
         b.held.head?.any fun t => (b.hold? 4 t).any fun h =>
           let c := { call t with target := ⟨t, path⟩ }
           let why : RefusalCode := ⟨.resourceExhausted, by decide⟩
           let out := Heap.operateIn b h c.attempt (some why)
           (Heap.step b (.defer t (some c))).2 == .refused .precheck &&
             (Heap.step b (.release t (some c))).2 == .released &&
             out.2.2 == some (.provider { grant with path, operation := 10 } why) &&
             out.2.1.ticket == t && denied out.1 out.2.1 c &&
             (Heap.operateIn out.1 out.2.1 { c.attempt with operation := 11 } none).1.held.isEmpty

-- Two live grants use the same provider. An ending for one cannot retire the other,
-- and moving the first invalidates its old call even though the ticket is unchanged.
#guard let second := { grant with operation := 12, object := .active 4 }
       (Heap.run? split permit [.reserve grant none, .reserve second none]).any fun b =>
         match b.held with
         | [u, t] => (b.hold? 4 t).any fun h =>
           let move : Heap.Attempt := ⟨13, 4, 0, grant.call, .resize 2 true⟩
           let (moved, cur, result) := Heap.operateIn b h move none
           let fresh := { call t with revision := 1 }
           let out := Heap.operateIn moved cur fresh.attempt none
           let later := Heap.step moved (.defer t (some fresh))
           result.isNone && cur.revision == 1 && cur.ticket == t &&
             (Heap.step b (.release t (some (call u)))).2 == .refused .precheck &&
             (Heap.operateIn b h (call u).attempt none).2.2 == some .precheck &&
             (Heap.step moved (.defer t (some (call t)))).2 == .refused .precheck &&
             (Heap.operateIn moved cur (call t).attempt none).2.2 == some .precheck &&
             out.2.2.isNone && out.1.held == [u] && later.1.pending == [t] &&
             (Heap.step later.1 (.finish t)).1.held == [u]
         | _ => false

end Triggers

namespace Resolution

private def separated (r : Heap.Route) : Heap.Route :=
  let records := r.guarantees.filterMap fun q =>
    q.mechanism.map fun id => Heap.ScopedMechanism.mk q.actor q.scope q.property id
  { r with
    guarantees := r.guarantees.map fun q => { q with mechanism := none }
    scopedMechanisms := r.scopedMechanisms ++ records }

private def demands (qs : List Heap.Requirement) :=
  qs.map fun q => { q with mechanism := none }
private def fixture (e : Heap.Entry) (qs lower : List Heap.Requirement) (ask : Bool) : Heap.Route :=
  { routeFor e with guarantees := qs ++ if ask then demands lower else [] }
private def reports (r : Heap.Route) := (checked r).map (·.reports)
private def narrow := allocations .decoded ++ allocations (.trigger 51) ++ allocations (.trigger 31)

/-- R5-02. Moving the same evidence off the requests preserves the complete emitted reports,
with and without additional demands for covered operations. -/
theorem sameDeployedEvidence (ask : Bool) :
    let a := fixture (nonalloc calm) (endings .part) (endings .decoded) ask
    let b := fixture (two calm) (allocations .part) narrow ask
    reports a = reports (separated a) ∧ reports b = reports (separated b) := by
  cases ask <;> exact ⟨rfl, rfl⟩

private def covered (e : Heap.Entry) (qs lower : List Heap.Requirement) (ask : Bool) : Bool :=
  let r := fixture e qs lower ask
  [r, separated r].all fun test =>
    rows test qs true && rows test lower ask &&
      (qs ++ lower).all fun q => Heap.keyMechanism test q.key == some 97

/-- Equality above is nonvacuous. Each narrower key is established, and admitted just when
that particular demand was added without repeating the reviewed mechanism. -/
theorem safeWhole :
    ([false, true].all fun ask =>
      covered (nonalloc calm) (endings .part) (endings .decoded) ask &&
      covered (two calm) (allocations .part) narrow ask) := by decide +kernel

private def refuses (r : Heap.Route) (failed : List Heap.Requirement) : Bool :=
  let keys := failed.map Heap.Requirement.key
  [r, separated r].all fun test =>
    rejected test keys && Heap.issues test .eachPart ==
      keys.map fun k => ⟨test.id, some k.actor, .conflict k⟩

/-- Every missing or adverse row has its precise key, diagnostic flags and setup refusal.
An independent bad path blocks whole-part establishment without spoiling a safe destructor. -/
theorem keyedRefusals :
    (let qs := allocations .part
     let lo := allocations .decoded
     let ask := fun e => fixture e qs lo true
     let slower := { calm with acquisition := .silent }
     let independent := { two calm with
       independentEndings := [⟨{ first bad with trigger := 72 }, .allocation⟩]
       declaration := { (two calm).declaration with
         paths := [first calm, last calm, { first bad with trigger := 72 }]
         domains := [(77, 91), (34, 39), (77, 91)] } }
     refuses (fixture (two calm) (demands qs) lo true) (qs ++ lo) &&
       refuses (ask (two bad)) (qs ++ lo) &&
       refuses (ask (two slower)) [req .acquire .part, req .acquire .decoded] &&
       refuses (ask independent) qs &&
       refuses (fixture (nonalloc calm) (demands (endings .part)) (endings .decoded) true)
         (endings .part ++ endings .decoded) &&
       refuses (fixture (nonalloc { calm with release := .silent }) (endings .part)
         (endings .decoded) true) [req .release .part, req .release .decoded]) := by
  decide +kernel

private def isolatedKey (q k : Heap.Requirement) : Bool :=
  let r := { routeFor (two calm) with guarantees := [q] }
  [r, separated r].all fun test => Heap.mechanismsFor test k.key == [none] &&
    !Heap.keyRequired test k.key && !Heap.keyEstablished test k.key

/-- Evidence cannot reverse direction, jump between siblings or cross identity or phase.
A matching scope still needs an operation of the requested kind. -/
theorem noLeak :
    (let q := req .acquire .part
     let d := req .acquire .decoded
     let t := req .acquire (.trigger 31)
     let startup := req .acquire .startup
     isolatedKey d q && isolatedKey d t && isolatedKey t d && isolatedKey t q &&
       isolatedKey t (req .acquire (.trigger 51)) && isolatedKey q startup &&
       isolatedKey startup d && isolatedKey { q with actor := .encode 2 } d &&
       isolatedKey { q with property := .recover } d &&
       isolatedKey { q with mechanism := none } d &&
       refuses (fixture (two calm) [q] [req .acquire (.trigger 71)] true)
         [req .acquire (.trigger 71)] &&
       refuses (fixture (nonalloc calm) [q] [d] true) [q, d]) := by decide +kernel

-- Placement is irrelevant even when another reviewed ID could establish the same rows.
#guard let r := { fixture (two calm) (allocations .part) narrow true with
         scopedMechanisms := [⟨.decode 2, .part, .acquire, 101⟩] }
       [r, separated r].all fun test =>
         Heap.keyMechanism test (req .acquire .decoded).key == some 97

end Resolution

end Scoped

end DirectTeardown

end Regression

/-! ## Systemic property wave SPW-1: setup-only preparation and named transition refusals -/

/-- A handle that already entered, or is no longer live, is stale; the fleet is unchanged. -/
theorem prepareSetupOnly_stale (f : Fleet) (h : Handle .setup) (process : Nat)
    (sites : List Heap.SetupSite) (gone : h.input ∈ f.entered ∨ h.input ∉ f.live) :
    prepareSetupOnly f h process sites = (f, .stale) := by
  unfold prepareSetupOnly
  dsimp only
  rw [ite_eq_left gone]

/-- A live handle on a memory past its open phase is refused as sealed; the fleet is unchanged. -/
theorem prepareSetupOnly_sealed (f : Fleet) (h : Handle .setup) (process : Nat)
    (sites : List Heap.SetupSite) (fresh : h.input ∉ f.entered) (live : h.input ∈ f.live)
    (closed : (f.memory h.input.memory).phase ≠ .openMemory) :
    prepareSetupOnly f h process sites = (f, .sealed) := by
  unfold prepareSetupOnly
  dsimp only
  rw [ite_eq_right (by simp [fresh, live]), ite_eq_left closed]

/-- Setup-only preparation is exclusive with any earlier bare, route or setup-only preparation
of the same setup: each is refused as a duplicate and the fleet is unchanged. -/
theorem prepareSetupOnly_duplicate (f : Fleet) (h : Handle .setup) (process : Nat)
    (sites : List Heap.SetupSite) (fresh : h.input ∉ f.entered) (live : h.input ∈ f.live)
    (opened : (f.memory h.input.memory).phase = .openMemory)
    (dup : (f.prepared.any (·.1 == h.input.setup) || f.routes.any (·.1 == h.input.setup) ||
      f.preparations.any (·.owner == h.input)) = true) :
    prepareSetupOnly f h process sites = (f, .duplicate) := by
  unfold prepareSetupOnly
  dsimp only
  rw [ite_eq_right (by simp [fresh, live]), ite_eq_right (by simp [opened]), ite_eq_left dup]

/-- Declarations that fail to account for the current intake are refused as `invalidSources`;
the fleet is unchanged. -/
theorem prepareSetupOnly_invalidSources (f : Fleet) (h : Handle .setup) (process : Nat)
    (sites : List Heap.SetupSite) (fresh : h.input ∉ f.entered) (live : h.input ∈ f.live)
    (opened : (f.memory h.input.memory).phase = .openMemory)
    (first : (f.prepared.any (·.1 == h.input.setup) || f.routes.any (·.1 == h.input.setup) ||
      f.preparations.any (·.owner == h.input)) = false)
    (bad : sourcesMatch (f.memory h.input.memory) sites = false) :
    prepareSetupOnly f h process sites = (f, .invalidSources) := by
  unfold prepareSetupOnly
  dsimp only
  rw [ite_eq_right (by simp [fresh, live]), ite_eq_right (by simp [opened]),
    ite_eq_right (by simp [first]), ite_eq_left (by simp [bad])]

/-- The only recording branch adds exactly one route-free preparation owned by this handle, with
the supplied process and declarations, and changes no other fleet field. -/
theorem prepareSetupOnly_recorded (f : Fleet) (h : Handle .setup) (process : Nat)
    (sites : List Heap.SetupSite) (fresh : h.input ∉ f.entered) (live : h.input ∈ f.live)
    (opened : (f.memory h.input.memory).phase = .openMemory)
    (first : (f.prepared.any (·.1 == h.input.setup) || f.routes.any (·.1 == h.input.setup) ||
      f.preparations.any (·.owner == h.input)) = false)
    (matched : sourcesMatch (f.memory h.input.memory) sites = true) :
    (prepareSetupOnly f h process sites).2 = .recorded ∧
    ∃ p : Preparation, p.owner = h.input ∧ p.route = none ∧ p.process = process ∧
      p.sites = sites ∧
      (prepareSetupOnly f h process sites).1 = { f with preparations := p :: f.preparations } := by
  unfold prepareSetupOnly
  dsimp only
  rw [ite_eq_right (by simp [fresh, live]), ite_eq_right (by simp [opened]),
    ite_eq_right (by simp [first]), ite_eq_right (by simp [matched])]
  exact ⟨rfl, _, rfl, rfl, rfl, rfl, rfl⟩

/-- Recording happens exactly when all four setup-only checks pass. -/
theorem prepareSetupOnly_recorded_iff (f : Fleet) (h : Handle .setup) (process : Nat)
    (sites : List Heap.SetupSite) :
    (prepareSetupOnly f h process sites).2 = .recorded ↔
      h.input ∉ f.entered ∧ h.input ∈ f.live ∧
      (f.memory h.input.memory).phase = .openMemory ∧
      (f.prepared.any (·.1 == h.input.setup) || f.routes.any (·.1 == h.input.setup) ||
        f.preparations.any (·.owner == h.input)) = false ∧
      sourcesMatch (f.memory h.input.memory) sites = true := by
  by_cases fresh : h.input ∈ f.entered
  · simp [prepareSetupOnly_stale f h process sites (Or.inl fresh), fresh]
  by_cases dead : h.input ∉ f.live
  · simp [prepareSetupOnly_stale f h process sites (Or.inr dead), dead]
  have live : h.input ∈ f.live := Classical.not_not.mp dead
  by_cases closed : (f.memory h.input.memory).phase ≠ .openMemory
  · simp [prepareSetupOnly_sealed f h process sites fresh live closed, closed]
  have opened : (f.memory h.input.memory).phase = .openMemory := Classical.not_not.mp closed
  cases first : (f.prepared.any (·.1 == h.input.setup) ||
      f.routes.any (·.1 == h.input.setup) || f.preparations.any (·.owner == h.input))
  · cases matched : sourcesMatch (f.memory h.input.memory) sites
    · simp [prepareSetupOnly_invalidSources f h process sites fresh live opened first matched]
    · exact ⟨fun _ => ⟨fresh, live, opened, rfl, rfl⟩, fun _ =>
        (prepareSetupOnly_recorded f h process sites fresh live opened first matched).1⟩
  · simp [prepareSetupOnly_duplicate f h process sites fresh live opened first]

/-- Every outcome other than `recorded` leaves the fleet exactly as it was. -/
theorem prepareSetupOnly_refusal_unchanged (f : Fleet) (h : Handle .setup) (process : Nat)
    (sites : List Heap.SetupSite) (refused : (prepareSetupOnly f h process sites).2 ≠ .recorded) :
    (prepareSetupOnly f h process sites).1 = f := by
  unfold prepareSetupOnly at refused ⊢
  dsimp only at refused ⊢
  repeat' split
  all_goals first | rfl | simp_all

/-- The outcome vocabulary is closed: setup-only preparation never reports a heap refusal. -/
theorem prepareSetupOnly_closed (f : Fleet) (h : Handle .setup) (process : Nat)
    (sites : List Heap.SetupSite) :
    (prepareSetupOnly f h process sites).2 = .stale ∨
    (prepareSetupOnly f h process sites).2 = .sealed ∨
    (prepareSetupOnly f h process sites).2 = .duplicate ∨
    (prepareSetupOnly f h process sites).2 = .invalidSources ∨
    (prepareSetupOnly f h process sites).2 = .recorded := by
  unfold prepareSetupOnly
  dsimp only
  repeat' split
  all_goals simp

/-- An isolated survival failure is named with the setup, route, process, claim and exposed
operations. -/
theorem transitionRefusal_survival (x : Input) (r : Heap.Route) (ref : Heap.Refusal)
    (route : Nat) (part : Option Heap.Actor) (c : Heap.SurvivalClaim) (es : List Heap.Exposed)
    (h : ref.issues = [⟨route, part, .survival c es⟩]) :
    transitionRefusal x r ref = .survivalExposed x.setup r.id r.process c es := by
  simp [transitionRefusal, h]

/-- A refusal without issues keeps the full heap diagnostic. -/
theorem transitionRefusal_no_issue (x : Input) (r : Heap.Route) (ref : Heap.Refusal)
    (h : ref.issues = []) : transitionRefusal x r ref = .heapRefused x.setup ref := by
  simp [transitionRefusal, h]

/-- A mixed refusal of two or more issues keeps the full heap diagnostic, even when one of them
is a survival failure. -/
theorem transitionRefusal_mixed (x : Input) (r : Heap.Route) (ref : Heap.Refusal)
    (i j : Heap.Issue) (rest : List Heap.Issue) (h : ref.issues = i :: j :: rest) :
    transitionRefusal x r ref = .heapRefused x.setup ref := by
  simp [transitionRefusal, h]

/-- A single issue of any non-survival cause keeps the full heap diagnostic. -/
theorem transitionRefusal_other_cause (x : Input) (r : Heap.Route) (ref : Heap.Refusal)
    (i : Heap.Issue) (h : ref.issues = [i]) (other : ∀ c es, i.cause ≠ .survival c es) :
    transitionRefusal x r ref = .heapRefused x.setup ref := by
  obtain ⟨route, part, cause⟩ := i
  unfold transitionRefusal
  split
  · rename_i c es hs
    rw [h] at hs
    cases hs
    exact absurd rfl (other c es)
  · rfl

/-- The survival name is produced by exactly a one-issue survival refusal. -/
theorem transitionRefusal_survival_iff (x : Input) (r : Heap.Route) (ref : Heap.Refusal)
    (c : Heap.SurvivalClaim) (es : List Heap.Exposed) :
    transitionRefusal x r ref = .survivalExposed x.setup r.id r.process c es ↔
      ∃ route part, ref.issues = [⟨route, part, .survival c es⟩] := by
  unfold transitionRefusal
  split
  · rename_i route part c' es' hs
    constructor
    · intro h
      cases h
      exact ⟨route, part, hs⟩
    · rintro ⟨route', part', h'⟩
      rw [hs] at h'
      cases h'
      rfl
  · rename_i hne
    constructor
    · intro h
      cases h
    · rintro ⟨route, part, h⟩
      exact absurd h (hne route part c es)

/-- Route validation names only heap or survival refusals at this setup; in particular it never
reports an invalid plan, a missing record, insufficient backing or an unprepared setup. -/
theorem transitionRefusal_closed (x : Input) (r : Heap.Route) (ref : Heap.Refusal) :
    transitionRefusal x r ref = .heapRefused x.setup ref ∨
    ∃ c es, transitionRefusal x r ref = .survivalExposed x.setup r.id r.process c es := by
  unfold transitionRefusal
  split
  · exact Or.inr ⟨_, _, rfl⟩
  · exact Or.inl rfl

private theorem checkSetupRoutes_error (x : Input) (comp : List (Input × Heap.Peer))
    (rs : List Heap.Route) (err : TransitionError)
    (h : checkSetupRoutes x comp rs = .error err) :
    ∃ r ∈ rs, ∃ ref, Heap.prepareIn (peersFor comp x r) r = .error ref ∧
      err = transitionRefusal x r ref := by
  induction rs with
  | nil => cases h
  | cons r rest ih =>
    unfold checkSetupRoutes at h
    dsimp only at h
    split at h
    · rename_i ref href
      cases h
      exact ⟨r, List.mem_cons_self, ref, href, rfl⟩
    · split at h
      · rename_i e he
        cases h
        obtain ⟨r', mem, ref, href, eq⟩ := ih he
        exact ⟨r', List.mem_cons_of_mem _ mem, ref, href, eq⟩
      · cases h

/-- Insufficient joint backing is reported first, naming the memory, the joint demand and the
linked budget. -/
theorem checkSetup_insufficientBacking (f : Fleet) (load : Nat → Load) (pending : List Input)
    (comp : List (Input × Heap.Peer)) (x : Input)
    (short : sufficient (f.memory x.memory) (jointLoad f load pending x.memory) = false) :
    checkSetup f load pending comp x =
      .error (.insufficientBacking x.memory (jointLoad f load pending x.memory)
        (f.memory x.memory).linked.budget) := by
  simp [checkSetup, short]

/-- With sufficient backing, the first prepared identifier lacking an admitted route record is
named together with its setup. -/
theorem checkSetup_missingRouteRecord (f : Fleet) (load : Nat → Load) (pending : List Input)
    (comp : List (Input × Heap.Peer)) (x : Input) (id : Nat)
    (backed : sufficient (f.memory x.memory) (jointLoad f load pending x.memory) = true)
    (missing : ((f.prepared.filter (·.1 == x.setup)).map (·.2)).find?
      (fun id => !(setupRoutes f x.setup).any (·.id == id)) = some id) :
    checkSetup f load pending comp x = .error (.missingRouteRecord x.setup id) := by
  unfold checkSetup
  dsimp only
  rw [ite_eq_right (by simp [backed])]
  split
  · rename_i id' hid
    rw [missing] at hid
    cases hid
    rfl
  · rename_i hnone
    rw [missing] at hnone
    cases hnone

/-- A route refusal is passed through unchanged, keeping its keyed diagnostic. -/
theorem checkSetup_route_refusal (f : Fleet) (load : Nat → Load) (pending : List Input)
    (comp : List (Input × Heap.Peer)) (x : Input) (err : TransitionError)
    (backed : sufficient (f.memory x.memory) (jointLoad f load pending x.memory) = true)
    (complete : ((f.prepared.filter (·.1 == x.setup)).map (·.2)).find?
      (fun id => !(setupRoutes f x.setup).any (·.id == id)) = none)
    (refused : checkSetupRoutes x comp (setupRoutes f x.setup) = .error err) :
    checkSetup f load pending comp x = .error err := by
  unfold checkSetup
  dsimp only
  rw [ite_eq_right (by simp [backed])]
  split
  · rename_i id' hid
    rw [complete] at hid
    cases hid
  · split
    · rename_i e he
      rw [refused] at he
      cases he
      rfl
    · rename_i reps hreps
      rw [refused] at hreps
      cases hreps

/-- An inventory mismatch after successful route checks is named `unprepared` for this setup. -/
theorem checkSetup_unprepared (f : Fleet) (load : Nat → Load) (pending : List Input)
    (comp : List (Input × Heap.Peer)) (x : Input) (reps : List Heap.Report)
    (backed : sufficient (f.memory x.memory) (jointLoad f load pending x.memory) = true)
    (complete : ((f.prepared.filter (·.1 == x.setup)).map (·.2)).find?
      (fun id => !(setupRoutes f x.setup).any (·.id == id)) = none)
    (routes : checkSetupRoutes x comp (setupRoutes f x.setup) = .ok reps)
    (inventory : inventoryMatches f x = false) :
    checkSetup f load pending comp x = .error (.unprepared x.setup) := by
  unfold checkSetup
  dsimp only
  rw [ite_eq_right (by simp [backed])]
  split
  · rename_i id' hid
    rw [complete] at hid
    cases hid
  · split
    · rename_i e he
      rw [routes] at he
      cases he
    · rw [ite_eq_left (by simp [inventory])]

/-- Unreconciled setup sources are reported last, through `sourceRefusal`. -/
theorem checkSetup_unreconciled (f : Fleet) (load : Nat → Load) (pending : List Input)
    (comp : List (Input × Heap.Peer)) (x : Input) (reps : List Heap.Report)
    (backed : sufficient (f.memory x.memory) (jointLoad f load pending x.memory) = true)
    (complete : ((f.prepared.filter (·.1 == x.setup)).map (·.2)).find?
      (fun id => !(setupRoutes f x.setup).any (·.id == id)) = none)
    (routes : checkSetupRoutes x comp (setupRoutes f x.setup) = .ok reps)
    (inventory : inventoryMatches f x = true)
    (sources : sourcesMatch (f.memory x.memory) (setupSites f x) = false) :
    checkSetup f load pending comp x = .error (sourceRefusal f x) := by
  unfold checkSetup
  dsimp only
  rw [ite_eq_right (by simp [backed])]
  split
  · rename_i id' hid
    rw [complete] at hid
    cases hid
  · split
    · rename_i e he
      rw [routes] at he
      cases he
    · rw [ite_eq_right (by simp [inventory]), ite_eq_left (by simp [sources])]

/-- When all five checks pass, the report carries exactly the setup disclosures and the route
reports in inventory order. -/
theorem checkSetup_accepts (f : Fleet) (load : Nat → Load) (pending : List Input)
    (comp : List (Input × Heap.Peer)) (x : Input) (reps : List Heap.Report)
    (backed : sufficient (f.memory x.memory) (jointLoad f load pending x.memory) = true)
    (complete : ((f.prepared.filter (·.1 == x.setup)).map (·.2)).find?
      (fun id => !(setupRoutes f x.setup).any (·.id == id)) = none)
    (routes : checkSetupRoutes x comp (setupRoutes f x.setup) = .ok reps)
    (inventory : inventoryMatches f x = true)
    (sources : sourcesMatch (f.memory x.memory) (setupSites f x) = true) :
    checkSetup f load pending comp x = .ok ⟨setupSites f x, reps⟩ := by
  unfold checkSetup
  dsimp only
  rw [ite_eq_right (by simp [backed])]
  split
  · rename_i id' hid
    rw [complete] at hid
    cases hid
  · split
    · rename_i e he
      rw [routes] at he
      cases he
    · rename_i reps' hreps
      rw [routes] at hreps
      cases hreps
      rw [ite_eq_right (by simp [inventory]), ite_eq_right (by simp [sources])]

/-- Closed refusal vocabulary of one setup check: every error is one of the five named causes,
each tied to this setup. -/
theorem checkSetup_error_closed (f : Fleet) (load : Nat → Load) (pending : List Input)
    (comp : List (Input × Heap.Peer)) (x : Input) (err : TransitionError)
    (h : checkSetup f load pending comp x = .error err) :
    err = .insufficientBacking x.memory (jointLoad f load pending x.memory)
      (f.memory x.memory).linked.budget ∨
    (∃ id, err = .missingRouteRecord x.setup id) ∨
    (∃ r ref, err = transitionRefusal x r ref) ∨
    err = .unprepared x.setup ∨ err = sourceRefusal f x := by
  unfold checkSetup at h
  dsimp only at h
  split at h
  · cases h
    exact Or.inl rfl
  split at h
  · cases h
    exact Or.inr (Or.inl ⟨_, rfl⟩)
  split at h
  · rename_i e he
    cases h
    obtain ⟨r, _, ref, _, eq⟩ := checkSetupRoutes_error x comp _ _ he
    exact Or.inr (Or.inr (Or.inl ⟨r, ref, eq⟩))
  split at h
  · cases h
    exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  split at h
  · cases h
    exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  · cases h

/-- No already-entered owner means nothing to recheck. -/
theorem checkEnteredSurvival_nil (f : Fleet) (comp : List (Input × Heap.Peer)) :
    checkEnteredSurvival f comp [] = .ok () := rfl

/-- An entered owner whose inventory no longer matches is named `unprepared`, before any later
owner is examined. -/
theorem checkEnteredSurvival_unprepared (f : Fleet) (comp : List (Input × Heap.Peer))
    (x : Input) (xs : List Input) (inventory : inventoryMatches f x = false) :
    checkEnteredSurvival f comp (x :: xs) = .error (.unprepared x.setup) := by
  simp [checkEnteredSurvival, inventory]

/-- An entered owner whose sources no longer reconcile is reported through `sourceRefusal`. -/
theorem checkEnteredSurvival_unreconciled (f : Fleet) (comp : List (Input × Heap.Peer))
    (x : Input) (xs : List Input) (inventory : inventoryMatches f x = true)
    (sources : sourcesMatch (f.memory x.memory) (setupSites f x) = false) :
    checkEnteredSurvival f comp (x :: xs) = .error (sourceRefusal f x) := by
  simp [checkEnteredSurvival, inventory, sources]

/-- A route refusal of an entered owner is passed through unchanged. -/
theorem checkEnteredSurvival_route_refusal (f : Fleet) (comp : List (Input × Heap.Peer))
    (x : Input) (xs : List Input) (err : TransitionError)
    (inventory : inventoryMatches f x = true)
    (sources : sourcesMatch (f.memory x.memory) (setupSites f x) = true)
    (refused : checkSetupRoutes x comp (setupRoutes f x.setup) = .error err) :
    checkEnteredSurvival f comp (x :: xs) = .error err := by
  simp [checkEnteredSurvival, inventory, sources, refused]

/-- An entered owner passing all three checks defers to the remaining owners. -/
theorem checkEnteredSurvival_cons (f : Fleet) (comp : List (Input × Heap.Peer))
    (x : Input) (xs : List Input) (reps : List Heap.Report)
    (inventory : inventoryMatches f x = true)
    (sources : sourcesMatch (f.memory x.memory) (setupSites f x) = true)
    (routes : checkSetupRoutes x comp (setupRoutes f x.setup) = .ok reps) :
    checkEnteredSurvival f comp (x :: xs) = checkEnteredSurvival f comp xs := by
  simp [checkEnteredSurvival, inventory, sources, routes]

/-- The recheck succeeds exactly when every entered owner passes all three checks. -/
theorem checkEnteredSurvival_ok_iff (f : Fleet) (comp : List (Input × Heap.Peer))
    (xs : List Input) :
    checkEnteredSurvival f comp xs = .ok () ↔
      ∀ x ∈ xs, inventoryMatches f x = true ∧
        sourcesMatch (f.memory x.memory) (setupSites f x) = true ∧
        ∃ reps, checkSetupRoutes x comp (setupRoutes f x.setup) = .ok reps := by
  induction xs with
  | nil => simp [checkEnteredSurvival]
  | cons x xs ih =>
    rw [List.forall_mem_cons, ← ih]
    cases inventory : inventoryMatches f x
    · simp [checkEnteredSurvival_unprepared f comp x xs inventory]
    cases sources : sourcesMatch (f.memory x.memory) (setupSites f x)
    · simp [checkEnteredSurvival_unreconciled f comp x xs inventory sources]
    cases routes : checkSetupRoutes x comp (setupRoutes f x.setup) with
    | error err =>
      simp [checkEnteredSurvival_route_refusal f comp x xs err inventory sources routes]
    | ok reps => simp [checkEnteredSurvival_cons f comp x xs reps inventory sources routes]

/-- Closed refusal vocabulary of the recheck: every error names an entered owner as unprepared,
unreconciled or route-refused. -/
theorem checkEnteredSurvival_error_closed (f : Fleet) (comp : List (Input × Heap.Peer))
    (xs : List Input) (err : TransitionError) (h : checkEnteredSurvival f comp xs = .error err) :
    ∃ x ∈ xs, err = .unprepared x.setup ∨ err = sourceRefusal f x ∨
      ∃ r ref, err = transitionRefusal x r ref := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    cases inventory : inventoryMatches f x
    · rw [checkEnteredSurvival_unprepared f comp x xs inventory] at h
      cases h
      exact ⟨x, List.mem_cons_self, Or.inl rfl⟩
    cases sources : sourcesMatch (f.memory x.memory) (setupSites f x)
    · rw [checkEnteredSurvival_unreconciled f comp x xs inventory sources] at h
      cases h
      exact ⟨x, List.mem_cons_self, Or.inr (Or.inl rfl)⟩
    cases routes : checkSetupRoutes x comp (setupRoutes f x.setup) with
    | error e =>
      rw [checkEnteredSurvival_route_refusal f comp x xs e inventory sources routes] at h
      cases h
      obtain ⟨r, _, ref, _, eq⟩ := checkSetupRoutes_error x comp _ _ routes
      exact ⟨x, List.mem_cons_self, Or.inr (Or.inr ⟨r, ref, eq⟩)⟩
    | ok reps =>
      rw [checkEnteredSurvival_cons f comp x xs reps inventory sources routes] at h
      obtain ⟨y, mem, hy⟩ := ih h
      exact ⟨y, List.mem_cons_of_mem _ mem, hy⟩

private theorem checkSetups_error (f : Fleet) (load : Nat → Load) (pending : List Input)
    (comp : List (Input × Heap.Peer)) (xs : List Input) (err : TransitionError)
    (h : checkSetups f load pending comp xs = .error err) :
    ∃ x ∈ xs, checkSetup f load pending comp x = .error err := by
  induction xs with
  | nil => cases h
  | cons x rest ih =>
    unfold checkSetups at h
    split at h
    · rename_i e he
      cases h
      exact ⟨x, List.mem_cons_self, he⟩
    · split at h
      · rename_i e he
        cases h
        obtain ⟨y, mem, hy⟩ := ih he
        exact ⟨y, List.mem_cons_of_mem _ mem, hy⟩
      · cases h

private theorem transitionRefusal_ne_invalidPlan (x : Input) (r : Heap.Route)
    (ref : Heap.Refusal) : transitionRefusal x r ref ≠ .invalidPlan := by
  rcases transitionRefusal_closed x r ref with h | ⟨c, es, h⟩ <;> rw [h] <;> simp

private theorem checkPlan_ne_invalidPlan (f : Fleet) (load : Nat → Load) (p : Plan) :
    checkPlan f load p ≠ .error .invalidPlan := by
  intro h
  unfold checkPlan at h
  dsimp only at h
  split at h
  · rename_i e he
    cases h
    obtain ⟨x, _, hx⟩ := checkSetups_error _ _ _ _ _ _ he
    rcases checkSetup_error_closed _ _ _ _ _ _ hx with h | ⟨_, h⟩ | ⟨r, ref, h⟩ | h | h
    · cases h
    · cases h
    · exact transitionRefusal_ne_invalidPlan x r ref h.symm
    · cases h
    · simp [sourceRefusal] at h
  · split at h
    · rename_i e he
      cases h
      obtain ⟨x, _, h | h | ⟨r, ref, h⟩⟩ := checkEnteredSurvival_error_closed _ _ _ _ he
      · cases h
      · simp [sourceRefusal] at h
      · exact transitionRefusal_ne_invalidPlan x r ref h.symm
    · cases h

/-- A plan failing schedule validation is refused as `invalidPlan`, before any admission
check. -/
theorem startAdmitted_invalidPlan (f : Fleet) (load : Nat → Load) (p : Plan)
    (h : start? f p = none) : startAdmitted f load p = .error .invalidPlan := by
  unfold startAdmitted
  split
  · rfl
  · rename_i c hc
    rw [h] at hc
    cases hc

/-- A scheduled plan refused by joint admission returns that named error unchanged. -/
theorem startAdmitted_refused (f : Fleet) (load : Nat → Load) (p : Plan)
    (err : TransitionError) (scheduled : (start? f p).isSome = true)
    (h : checkPlan f load p = .error err) : startAdmitted f load p = .error err := by
  unfold startAdmitted
  split
  · rename_i hnone
    simp [hnone] at scheduled
  · split
    · rename_i e he
      rw [h] at he
      cases he
      rfl
    · rename_i reps hreps
      rw [h] at hreps
      cases hreps

/-- `invalidPlan` is reported for exactly a plan failing schedule validation: no admission check
can produce it. -/
theorem startAdmitted_invalidPlan_iff (f : Fleet) (load : Nat → Load) (p : Plan) :
    startAdmitted f load p = .error .invalidPlan ↔ start? f p = none := by
  refine ⟨fun h => ?_, startAdmitted_invalidPlan f load p⟩
  cases hs : start? f p with
  | none => rfl
  | some c =>
    cases hc : checkPlan f load p with
    | error err =>
      rw [startAdmitted_refused f load p err (by simp [hs]) hc] at h
      cases h
      exact absurd hc (checkPlan_ne_invalidPlan f load p)
    | ok reps =>
      unfold startAdmitted at h
      split at h
      · rename_i hnone
        rw [hs] at hnone
        cases hnone
      · split at h
        · rename_i e he
          rw [hc] at he
          cases he
        · cases h

/-- A scheduled and admitted plan mints a call recording exactly this fleet, load, plan and
report list, with the new load commitments and reports placed ahead of the persisted ones. -/
theorem startAdmitted_admits (f : Fleet) (load : Nat → Load) (p : Plan)
    (reps : List (Input × TransportReport)) (scheduled : (start? f p).isSome = true)
    (h : checkPlan f load p = .ok reps) :
    ∃ c, startAdmitted f load p = .ok c ∧ c.before = f ∧ c.load = load ∧ c.reports = reps ∧
      c.call.plan = p ∧ c.call.required = targets f p ∧
      c.call.fleet.admittedLoads = p.succeeded.map (fun x => (x, load x.setup)) ++ f.admittedLoads ∧
      c.call.fleet.emittedReports = reps ++ f.emittedReports := by
  unfold startAdmitted
  split
  · rename_i hnone
    simp [hnone] at scheduled
  · split
    · rename_i e he
      rw [h] at he
      cases he
    · rename_i reps' hreps
      rw [h] at hreps
      cases hreps
      exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Success requires both schedule validation and joint admission; nothing else mints a call. -/
theorem startAdmitted_ok_iff (f : Fleet) (load : Nat → Load) (p : Plan) :
    (∃ c, startAdmitted f load p = .ok c) ↔
      (start? f p).isSome = true ∧ ∃ reps, checkPlan f load p = .ok reps := by
  constructor
  · rintro ⟨c, h⟩
    cases hs : start? f p with
    | none => rw [startAdmitted_invalidPlan f load p hs] at h; cases h
    | some call =>
      cases hc : checkPlan f load p with
      | error err => rw [startAdmitted_refused f load p err (by simp [hs]) hc] at h; cases h
      | ok reps => exact ⟨rfl, reps, rfl⟩
  · rintro ⟨scheduled, reps, h⟩
    obtain ⟨c, hc, _⟩ := startAdmitted_admits f load p reps scheduled h
    exact ⟨c, hc⟩

end UPProtocol.Basics.Transition
