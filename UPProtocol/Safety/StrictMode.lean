import UPProtocol.Prelude

/-!
# Initialization, scoped findings and the one-way runtime boundary

* safety/elements/up-rust/strict-mode/states.adoc — req~ssr-strict-states~1
* safety/elements/up-rust/strict-mode/how-checks-run.adoc — req~ssr-strict-lock~1,
  req~ssr-strict-no-runtime-checker~1
* safety/elements/up-rust/strict-mode/severities-and-refusals.adoc —
  req~ssr-strict-severities~1, req~ssr-strict-enforce-refuses~1,
  req~ssr-strict-enforce-refuses-transition~1, req~ssr-strict-refusal-route-scoped~1
* safety/elements/up-rust/strict-mode/acknowledgements-and-deviations.adoc —
  req~ssr-strict-deviation-refused~1, req~ssr-strict-ack-scope-bound~1
* safety/requirements/up-rust/up-l1/runtime/qos-timing-and-overflow.adoc —
  req~ssr-claim-unestablished-refused~1, req~ssr-claim-not-requested-by-level-or-mode~1
* safety/requirements/up-rust/up-l1/runtime/mode-entry.adoc — req~ssr-mode-entry~1
* safety/requirements/up-rust/up-l1/runtime/mode-one-way-and-init-failure.adoc —
  req~ssr-mode-one-way~1

One transport is in view. Each input deviation is already expanded to one record
per reached route. The configuration is fixed throughout a trace.
-/

namespace UPProtocol.Safety.StrictMode

/-- The four policy settings, independent of the lifecycle. -/
inductive Mode where
  | off | report | enforce | locked
  deriving DecidableEq

/-- Only enforcement and its build-locked form add strict refusals. -/
def Mode.enforcing : Mode → Bool
  | .enforce | .locked => true
  | _ => false

/-- Reject a deployment that contradicts the build. Omission selects the build default. -/
def selectMode (strictBuild : Bool) (requested : Option Mode) : Option Mode :=
  match strictBuild, requested with
  | true, none | true, some .locked => some .locked
  | true, _ | false, some .locked => none
  | false, m => some (m.getD .off)

/-- Deployment data cannot switch a strict build to a weaker policy. -/
theorem locked_only (m : Option Mode) (selected : Mode)
    (h : selectMode true m = some selected) : selected = .locked := by
  cases m with
  | none => exact (Option.some.inj h).symm
  | some mode => cases mode <;> simp_all [selectMode]

/-- A finding for one route, the whole setup, or the transport being transitioned. -/
inductive Scope where
  | routeScoped (route : Nat)
  | setupScoped
  | transportScoped
  deriving DecidableEq

/-- Each finding has a single severity. -/
inductive Severity where
  | forbidden | denied | warning
  deriving DecidableEq

/-- A parsed acknowledgement names one ID, with mandatory metadata checked at input. -/
structure Acknowledgement where
  identifier : Nat
  revision : Nat
  hasReference : Bool
  hasApprover : Bool
  hasDate : Bool
  deriving DecidableEq

/-- Exact ID and revision match within the reached record's scope. -/
def current (id revision : Nat) : Option Acknowledgement → Bool
  | none => false
  | some a => a.identifier == id && a.revision == revision &&
      a.hasReference && a.hasApprover && a.hasDate

/-- Known failures enter as violations. Only reached deviations carry acknowledgements. -/
inductive Evidence where
  | violation (subject : Scope)
  | deviation (route id revision : Nat) (ack : Option Acknowledgement)
  | caution (subject : Scope)
  | external
  deriving DecidableEq

/-- A finding carries both the affected subject and the severity. -/
structure Finding where
  subject : Scope
  severity : Severity
  deriving DecidableEq

/-- Off runs no checks. External checks belong to their owning part. -/
def check (mode : Mode) (input : Evidence) : Option Finding :=
  if mode = .off then none else
    match input with
    | .violation s => some ⟨s, .forbidden⟩
    | .deviation r id rev ack =>
        some ⟨.routeScoped r, if current id rev ack then .warning else .denied⟩
    | .caution s => some ⟨s, .warning⟩
    | .external => none

-- SPEC-GAP [L05-GAP-01]: RF2/RF3 need synthetic non-route denied inputs, as in RF6.
/-- Production of a denied finding implies an actual route, even in Report. -/
theorem denied_is_route_scoped (m : Mode) (e : Evidence) (s : Scope)
    (h : check m e = some ⟨s, .denied⟩) : ∃ route, s = .routeScoped route := by
  cases e <;> simp [check] at h
  exact ⟨_, h.2.1.symm⟩

/-- A raised revision invalidates even an otherwise complete acknowledgement. -/
theorem stale_denied (m : Mode) (r id rev : Nat) (a : Acknowledgement)
    (active : m ≠ .off) (stale : a.revision < rev) :
    check m (.deviation r id rev (some a)) = some ⟨.routeScoped r, .denied⟩ := by
  simp [check, active, current, Nat.ne_of_lt stale]

/-- An independently testable refusal dispatcher, including synthetic RF6 input. -/
inductive Refusal where
  | build (route : Nat)
  | transition
  deriving DecidableEq

/-- Dispatch one finding, keeping route-build and transition failures distinct. -/
def refuse (m : Mode) (f : Finding) : Option Refusal :=
  if m.enforcing && f.severity != .warning then
    match f.subject with
    | .routeScoped r => some (.build r)
    | .setupScoped | .transportScoped => some .transition
  else none

/-- RF2 and RF3 cover even injected denied findings. Off and Report add no refusal. -/
theorem rf2_rf3 (s : Severity) :
    refuse .off ⟨.setupScoped, s⟩ = none ∧ refuse .report ⟨.setupScoped, s⟩ = none ∧
    refuse .off ⟨.transportScoped, s⟩ = none ∧ refuse .report ⟨.transportScoped, s⟩ = none := by
  cases s <;> decide

/-- RF5 and RF7 confine a denial to its route. It cannot itself refuse a transition. -/
theorem denied_targets_only_route (m : Mode) (r : Nat) (active : m.enforcing = true) :
    refuse m ⟨.routeScoped r, .denied⟩ = some (.build r) := by
  simp [refuse, active]

/-- RF6 rejects a non-route denial at transition, including in Locked. -/
theorem synthetic_denial (m : Mode) (active : m.enforcing = true) :
    refuse m ⟨.setupScoped, .denied⟩ = some .transition ∧
    refuse m ⟨.transportScoped, .denied⟩ = some .transition := by
  simp [refuse, active]

/-- RF1 leaves external-part findings to their own rules. -/
theorem external_ignored (m : Mode) : check m .external = none := by
  simp [check]

/-- The strict report preserves each generated finding. Off has no report. -/
def report (m : Mode) (es : List Evidence) : Option (List Finding) :=
  if m = .off then none else some (es.filterMap (check m))

/-- RF2 and RF3 record reachable violations and cautions in Report alone. -/
theorem report_without_refusal (s : Scope) :
    report .report [.violation s, .caution s] = some [⟨s, .forbidden⟩, ⟨s, .warning⟩] ∧
    report .off [.violation s, .caution s] = none := by
  exact ⟨rfl, rfl⟩

/-- Explicit scope request and package evidence. A QM request requires no safety scope. -/
structure Route where
  key : Nat
  required : SafetyLevel
  established : SafetyLevel
  capabilityFits : Bool
  envelopeFits : Bool
  storagePlaced : Bool
  deriving DecidableEq

/-- Frozen inputs to a single transport. The checked policy is independent of strict mode. -/
structure Setup where
  strictBuild : Bool
  requested : Option Mode
  routes : List Route
  evidence : List Evidence
  clocksAndProviderReady : Bool
  deriving DecidableEq

/-- Strict mode adds only those refusals targeting this build or transition. -/
def clear (m : Mode) (es : List Evidence) (target : Refusal) : Bool :=
  es.all fun e => decide ((check m e).bind (refuse m) ≠ some target)

/-- RF7 prevents an unrelated denial from refusing this route. -/
theorem unrelated_deviation (m : Mode) (r other id rev : Nat) (different : other ≠ r) :
    clear m [.deviation other id rev none] (.build r) = true := by
  cases m <;> simp [clear, check, refuse, current, Mode.enforcing, different]

/-- A single matching refusal anywhere in a report blocks its own admission target. -/
theorem refusal_blocks (m : Mode) (es : List Evidence) (target : Refusal) (e : Evidence)
    (present : e ∈ es) (blocked : (check m e).bind (refuse m) = some target) :
    clear m es target = false := by
  apply Bool.eq_false_iff.mpr
  intro allClear
  exact of_decide_eq_true (List.all_eq_true.mp allClear e present) blocked

/-- The checked policy always runs. The returned level is the explicitly admitted scope. -/
def admit (m : Mode) (es : List Evidence) (r : Route) : Option SafetyLevel :=
  if r.capabilityFits && r.envelopeFits && r.storagePlaced && clear m es (.build r.key) then
    match r.required, r.established with
    | .asilB, .qm => none
    | .asilB, .asilB => some .asilB
    | .qm, _ => some .qm
  else none

/-- An unacknowledged deviation cannot be hidden by other records in the same report. -/
theorem missing_ack_refused (m : Mode) (es : List Evidence) (r : Route) (id rev : Nat)
    (active : m.enforcing = true) (reached : .deviation r.key id rev none ∈ es) :
    admit m es r = none := by
  have refused : (check m (.deviation r.key id rev none)).bind (refuse m) =
      some (.build r.key) := by
    cases m <;> simp_all [Mode.enforcing, check, refuse, current]
  have blocked := refusal_blocks m es _ _ reached refused
  simp [admit, blocked]

/-- Zero silent downgrade includes both evidence and freedom from a strict build refusal. -/
theorem zero_silent_downgrade (m : Mode) (es : List Evidence) (r : Route) (l : SafetyLevel)
    (required : r.required = .asilB) (ok : admit m es r = some l) :
    l = .asilB ∧ r.established = .asilB ∧ clear m es (.build r.key) = true := by
  unfold admit at ok
  split at ok
  next pass =>
    cases h : r.established <;> simp [required, h] at ok
    exact ⟨ok.symm, rfl, (Bool.and_eq_true _ _).mp pass |>.2⟩
  next => contradiction

/-- RF8 and RF9 preserve a core refusal even in Off and Report. -/
theorem core_refusal (m : Mode) (es : List Evidence) (r : Route)
    (bad : r.capabilityFits = false) : admit m es r = none := by
  simp [admit, bad]

/-- Every declared route must pass its build and the transport must pass transition. -/
def ready (c : Setup) : Bool :=
  match selectMode c.strictBuild c.requested with
  | none => false
  | some m => c.clocksAndProviderReady && clear m c.evidence .transition &&
      c.routes.all fun r => (admit m c.evidence r).isSome

/-- A refinement of initialization and runtime. Degradation and stop are supervisory. -/
inductive Phase where
  | init | configuring | sealed | running | degraded | safeStop
  deriving DecidableEq

/-- Runtime has no setup operation. The supervisor can only degrade or stop this instance. -/
inductive Event where
  | configure | seal | start | fault | stop
  deriving DecidableEq

/-- A failed check terminates this attempt. The runtime branch never calls the policy. -/
def step (c : Setup) : Phase → Event → Option Phase
  | .init, .configure => some .configuring
  | .configuring, .seal => if ready c then some .sealed else none
  | .sealed, .start => some .running
  | .running, .fault => some .degraded
  | .running, .stop | .degraded, .stop => some .safeStop
  | _, _ => none

/-- Replay an entire attempt, propagating the first refusal. -/
def run (c : Setup) (p : Phase) : List Event → Option Phase
  | [] => some p
  | e :: events => (step c p e).bind fun next => run c next events

/-- The post-seal invariant records successful admission without rechecking at runtime. -/
def Certified (c : Setup) (p : Phase) : Prop :=
  p = .init ∨ p = .configuring ∨ ready c = true

/-- Each accepted step establishes or preserves the seal. -/
theorem step_certified (c : Setup) (p q : Phase) (e : Event)
    (before : Certified c p) (h : step c p e = some q) : Certified c q := by
  cases p <;> cases e <;> simp_all [Certified, step]

/-- Every successful trace from a certified phase retains the admission invariant. -/
theorem run_certified (c : Setup) (p q : Phase) (events : List Event)
    (start : Certified c p) (h : run c p events = some q) : Certified c q := by
  induction events generalizing p with
  | nil => simp [run] at h; exact h ▸ start
  | cons e rest ih =>
    obtain ⟨next, taken, tail⟩ := Option.bind_eq_some_iff.mp h
    exact ih next (step_certified c p next e start taken) tail

/-- Runtime cannot reopen setup, even from a degraded or stopped instance. -/
theorem one_way (c : Setup) (p q : Phase) (e : Event)
    (runtime : p = .running ∨ p = .degraded ∨ p = .safeStop)
    (h : step c p e = some q) : q = .degraded ∨ q = .safeStop := by
  rcases runtime with rfl | rfl | rfl <;> cases e <;> simp_all [step]

/-- No successful startup trace can bypass a route refusal or a transition refusal. -/
theorem running_admission (c : Setup) (events : List Event) (m : Mode) (r : Route)
    (running : run c .init events = some .running)
    (policy : selectMode c.strictBuild c.requested = some m)
    (member : r ∈ c.routes) (required : r.required = .asilB) :
    admit m c.evidence r = some .asilB ∧ r.established = .asilB ∧
    clear m c.evidence (.build r.key) = true ∧ clear m c.evidence .transition = true := by
  have cert := run_certified c .init .running events (.inl rfl) running
  simp [Certified, ready, policy] at cert
  obtain ⟨l, h⟩ := Option.isSome_iff_exists.mp (cert.2 r member)
  obtain ⟨rfl, scope, built⟩ := zero_silent_downgrade m c.evidence r l required h
  exact ⟨h, scope, built, cert.1.2⟩

/-- A minimal explicitly assured route for executable startup and composition checks. -/
def exampleRoute : Route := ⟨7, .asilB, .asilB, true, true, true⟩

/-- A locked deployment with a reported, non-blocking caution. -/
def exampleSetup : Setup := ⟨true, none, [exampleRoute], [.caution .setupScoped], true⟩

/-- The successful initialization path. -/
def startup : List Event := [.configure, .seal, .start]

#guard run exampleSetup .init startup = some .running
#guard run exampleSetup .init (startup ++ [.fault, .stop]) = some .safeStop
#guard run exampleSetup .init (startup ++ [.configure]) = none
#guard run exampleSetup .init [.configure, .start] = none
#guard run { exampleSetup with requested := some .report } .init startup = none
#guard run { exampleSetup with evidence := [.violation .transportScoped] } .init startup = none
#guard run { exampleSetup with evidence := [.deviation 7 9 2 none] } .init startup = none
#guard run { exampleSetup with evidence := [.deviation 8 9 2 none] } .init startup = some .running
#guard admit .off [] { exampleRoute with established := .qm } = none
#guard admit .report [.violation (.routeScoped 7)] exampleRoute = some .asilB
#guard admit .enforce [.violation (.routeScoped 7)] exampleRoute = none
#guard admit .locked [.deviation 7 9 2 (some ⟨9, 2, true, true, true⟩)] exampleRoute = some .asilB
#guard admit .locked [.deviation 7 9 2 (some ⟨9, 1, true, true, true⟩)] exampleRoute = none
#guard admit .enforce [.caution .setupScoped, .deviation 7 9 2 none] exampleRoute = none
#guard admit .locked [.external] exampleRoute = some .asilB
#guard admit .off [.caution .setupScoped] { exampleRoute with capabilityFits := false } = none
#guard report .off [.deviation 7 9 2 none] = none
#guard report .report [.deviation 7 9 2 none] = some [⟨.routeScoped 7, .denied⟩]

end UPProtocol.Safety.StrictMode
