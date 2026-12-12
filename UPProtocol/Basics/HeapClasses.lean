import UPProtocol.Basics.Permits

/-!
# Heap-class derivation at the transition
`basics/resources/heap-classes-and-permits.adoc` — `req~sdk-heap-declared~1`,
`req~sdk-heap-route-class-derived~1`, `req~sdk-heap-route-class-from-binding~1`,
`req~sdk-heap-route-class-from-providers~1`, `req~sdk-heap-route-class-checked~1`,
`def~p1-native-class2-permit~1`. `basics/resources/heap-refusals-and-reports.adoc` —
`req~sdk-heap-native-allocation-refused~1`, `req~sdk-heap-missing-class-refused~1`.
`basics/configurations.adoc` — `req~sdk-owned-frame-extension-admitted-by-declaration~1`.

The Prelude names are tags. Class 2 means middleware under a named permit and
Class 3 permits serialized allocation. Class 3 does not imply infinite demand.
-/

namespace UPProtocol.Basics.Heap

open HeapClass

/-- Class order for comparing declarations. -/
def rank : HeapClass → Nat
  | .class1NoHeap => 1
  | .class2BoundedHeap => 2
  | .class3Unbounded => 3

/-- Maximum of the declarations. The empty tail contributes no allocation. -/
def highest : List HeapClass → HeapClass
  | [] => .class1NoHeap
  | c :: cs => if rank (highest cs) ≤ rank c then c else highest cs

/-- The derived class is the least upper bound of precisely the inputs supplied. -/
theorem highest_iff (classes : List HeapClass) (cap : HeapClass) :
    rank (highest classes) ≤ rank cap ↔ ∀ c ∈ classes, rank c ≤ rank cap := by
  induction classes with
  | nil => cases cap <;> decide
  | cons c cs ih =>
    rw [highest, List.forall_mem_cons, ← ih]
    split <;> omega

/-- Each input, including a final provider or a release-only decoder, contributes its floor. -/
theorem includes_each (classes : List HeapClass) (c : HeapClass) (used : c ∈ classes) :
    rank c ≤ rank (highest classes) :=
  (highest_iff classes _).mp (Nat.le_refl _) c used

/-- Missing class and policy are represented explicitly. Naming and completeness
record external reviews of allocator/domain names and all reached dependencies. -/
structure Part where
  stated : Option HeapClass
  policy : Option Policy
  dependenciesIncluded : Bool
  allocatorsAndDomainsNamed : Bool
  deriving DecidableEq, Repr

/-- A route can use several directions of several wires and several providers. -/
inductive Source where
  | encode
  | decode
  | provider
  deriving DecidableEq, Repr

/-- The binding is always used. Other declarations contribute only where used. -/
structure Use where
  source : Source
  used : Bool
  part : Part
  deriving DecidableEq, Repr

/-- A native binding's Class 2 activity is solely in middleware. Its own allocation is Class 3. -/
inductive RouteKind where
  | native
  | serialized
  deriving DecidableEq, Repr

/-- A prepared route at its heap check, with prior setup checks discharged separately. -/
structure Route where
  name : String
  kind : RouteKind
  declared : Option HeapClass
  binding : Part
  inputs : List Use
  permit : Option Permit
  deriving DecidableEq, Repr

/-- A refusal identifies the route and a specific failing check. -/
inductive Reason where
  | incomplete
  | missingPermit
  | nativeAllocation
  | understated
  | overstated
  deriving DecidableEq, Repr

/-- The result reports a surviving binding permit even on a mixed serialized route. -/
inductive Verdict where
  | admitted (actual : HeapClass) (permit : Option Permit)
  | refused (route : String) (reason : Reason)
  deriving DecidableEq, Repr

/-- A used provider states policy even at Class 1. Class 3 wires and bindings name allocators. -/
def Part.complete (p : Part) (provider : Bool) : Bool :=
  p.dependenciesIncluded && p.stated.any fun c =>
    (!provider && c == .class1NoHeap || p.policy.any Policy.complete) &&
    (provider || c != .class3Unbounded || p.allocatorsAndDomainsNamed)

namespace Route

/-- Project the used wire directions and providers, ignoring all unused directions. -/
def used (r : Route) : List Use := r.inputs.filter Use.used

/-- Include the binding exactly once. -/
def parts (r : Route) : List Part := r.binding :: r.used.map Use.part

/-- Compute a class only if every used part actually declares one. -/
def derived? (r : Route) : Option HeapClass :=
  if r.parts.all (fun p => p.stated.isSome) then some (highest (r.parts.filterMap Part.stated))
  else none

/-- Every used declaration is bounded by the derived class. -/
theorem covers_parts (r : Route) (c k : HeapClass) (p : Part) (hp : p ∈ r.parts)
    (stated : p.stated = some k) (computed : r.derived? = some c) : rank k ≤ rank c := by
  unfold derived? at computed
  split at computed
  · cases computed
    exact includes_each _ _ (List.mem_filterMap.mpr ⟨p, hp, stated⟩)
  · contradiction

/-- Even an incomplete or allocating unused direction leaves the derived class unchanged. -/
theorem unused_ignored (r : Route) (source : Source) (p : Part) :
    ({ r with inputs := ⟨source, false, p⟩ :: r.inputs }).derived? = r.derived? := by
  simp [derived?, parts, used]

/-- Policies, names and reachable dependencies for the binding and every used input. -/
def complete (r : Route) : Bool :=
  r.binding.complete false && r.used.all (fun u => u.part.complete (u.source == .provider))

-- SPEC-GAP [L01-GAP-04]: Policy rules mention Class 2 wires and providers,
-- while permit attachment names the binding. Require a binding-attached permit
-- for any used Class 2 contribution, even if the maximum is Class 3.
/-- A mixed route must keep its Class 2 obligations independently of the maximum. -/
def needsPermit (r : Route) : Bool := r.parts.any (fun p => p.stated == some .class2BoundedHeap)

/-- A native route allows only nonallocating wire directions and providers. -/
def nativeConflict (r : Route) : Bool :=
  r.kind == .native && (r.binding.stated == some .class3Unbounded ||
    r.used.any (fun u => decide (u.part.stated ≠ some .class1NoHeap)))

-- SPEC-GAP [L01-GAP-05]: The transition requires named refusals but does not
-- order simultaneous defects. Choose a deterministic first diagnostic here.
/-- Compare a complete route declaration with its computed class. -/
def check (r : Route) : Verdict :=
  match r.declared, r.derived? with
  | some stated, some actual =>
    if !r.complete then .refused r.name .incomplete
    else if r.nativeConflict then .refused r.name .nativeAllocation
    else if r.needsPermit && !r.permit.any Permit.complete then .refused r.name .missingPermit
    else if rank stated < rank actual then .refused r.name .understated
    else if rank actual < rank stated then .refused r.name .overstated
    else .admitted actual (if r.needsPermit then r.permit else none)
  | _, _ => .refused r.name .incomplete

/-- Equal ranks identify the same heap class. -/
theorem rank_unique (a b : HeapClass) (h : rank a = rank b) : a = b := by
  cases a <;> cases b <;> simp_all [rank]

/-- Admission proves exact agreement and excludes native allocation conflicts. -/
theorem admitted_exact (r : Route) (c : HeapClass) (p : Option Permit)
    (ok : r.check = .admitted c p) :
    r.declared = some c ∧ r.derived? = some c ∧ r.complete = true ∧ r.nativeConflict = false := by
  unfold check at ok
  split at ok
  · rename_i stated actual decl computed
    iterate 5
      split at ok <;> try contradiction
    have equal : stated = actual := rank_unique _ _ (by omega)
    grind
  · contradiction

/-- Even Class 3 admission preserves an independently required Class 2 permit. -/
theorem permit_survives (r : Route) (c : HeapClass) (p : Option Permit)
    (needs : r.needsPermit = true) (ok : r.check = .admitted c p) :
    p = r.permit ∧ p.any Permit.complete = true := by
  unfold check at ok
  split at ok <;> simp [needs] at ok <;> grind

/-- No native route that reaches a wire or provider allocation can be admitted. -/
theorem native_inputs (r : Route) (c : HeapClass) (p : Option Permit)
    (native : r.kind = .native) (ok : r.check = .admitted c p) :
    ∀ u ∈ r.used, u.part.stated = some .class1NoHeap := by
  have clear := (admitted_exact r c p ok).2.2.2
  simp [nativeConflict, native] at clear
  exact clear.2

end Route

private def policy : Policy := ⟨true, true, true, true, true⟩
private def noHeap : Part := ⟨some class1NoHeap, some policy, true, false⟩
private def middleware : Part := { noHeap with stated := some class2BoundedHeap }
private def allocator : Part := ⟨some class3Unbounded, some policy, true, true⟩
private def permit : Permit :=
  ⟨"connection", "mw", "1.2.3", "eight", ["connect", "release"], "local",
    some ⟨128, 8, 2⟩, true, policy⟩
private def native : Route :=
  ⟨"A", .native, some class1NoHeap, noHeap,
    [⟨.encode, false, allocator⟩, ⟨.decode, true, noHeap⟩, ⟨.provider, true, noHeap⟩], none⟩
private def permitted : Route :=
  { native with binding := middleware, declared := some class2BoundedHeap, permit := some permit }
private def mixed : Route :=
  { permitted with
    kind := .serialized, declared := some class3Unbounded,
    inputs := [⟨.encode, true, noHeap⟩, ⟨.decode, true, allocator⟩, ⟨.provider, true, noHeap⟩] }

#guard native.check = .admitted class1NoHeap none
#guard permitted.check = .admitted class2BoundedHeap (some permit)
#guard mixed.check = .admitted class3Unbounded (some permit)
#guard ({ mixed with permit := none }).check = .refused "A" .missingPermit
#guard ({ permitted with permit := some { permit with boundsJustified := false } }).check =
  .refused "A" .missingPermit
#guard ({ permitted with permit := some { permit with operations := [] } }).check =
  .refused "A" .missingPermit
#guard ({ permitted with permit := some { permit with policy.exhaustion := false } }).check =
  .refused "A" .missingPermit
#guard ({ mixed with declared := some class2BoundedHeap }).check = .refused "A" .understated
#guard ({ native with kind := .serialized, declared := some class3Unbounded }).check =
  .refused "A" .overstated
#guard ({ native with declared := none }).check = .refused "A" .incomplete
#guard ({ native with binding.stated := none }).derived? = none
#guard ({ native with binding.dependenciesIncluded := false }).check = .refused "A" .incomplete
#guard ({ native with inputs := [⟨.provider, true, allocator⟩] }).check = .refused "A" .nativeAllocation
#guard ({ native with binding := allocator }).check = .refused "A" .nativeAllocation
#guard ({ native with inputs := [⟨.decode, true, middleware⟩] }).check = .refused "A" .nativeAllocation
#guard ({ mixed with inputs := [⟨.encode, true, allocator⟩] }).derived? = some class3Unbounded
#guard ({ mixed with inputs := [⟨.provider, true, noHeap⟩, ⟨.provider, true, allocator⟩] }).check =
  .admitted class3Unbounded (some permit)
#guard ({ mixed with inputs := [⟨.provider, true, { allocator with policy := none }⟩] }).check =
  .refused "A" .incomplete

end UPProtocol.Basics.Heap
