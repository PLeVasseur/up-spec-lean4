-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Thm.Basics.HeapClasses

/-!
# Executable ground tests and concrete regressions for `UPProtocol.Thm.Basics.HeapClasses`

Relocated from `UPProtocol.Thm.Basics.HeapClasses` so `UPProtocol/Thm/` holds strictly symbolic parameterized theorems.
-/

namespace UPProtocol

namespace Basics

namespace Heap
open HeapClass
variable {r : Route}

/-- Deliberate negative control: the binding-only reading would omit a Class 2 provider that
`req~sdk-heap-class2-permit~2` requires to carry a permit; only `eachPart` certifies. -/
theorem attachment_gap :
    needsPermit .bindingOnly (.provider 9) .class2PermittedMiddleware = false ∧
    needsPermit .eachPart (.provider 9) .class2PermittedMiddleware = true := by decide

variable {others : List Peer}

namespace Regression

/-- A small configuration for padding members. -/
def tiny : Configuration := ⟨"middleware", "1.0.2", "tiny", 1, 0, 128, none⟩

/-- The binding's exact scope on route 1. -/
def scB : Scope := ⟨1, .binding 1, peers, [step], []⟩

/-- The encoder's exact scope on route 1. -/
def scE : Scope := ⟨1, .encode 2, peers, [step], []⟩

/-- A fictitious padding member. -/
def scX : Scope := ⟨1, .provider 77, tiny, [step], []⟩

/-- A second fictitious padding member. -/
def scY : Scope := ⟨1, .provider 78, tiny, [step], []⟩

/-- A justified direct permit for the binding. -/
def good : Permit := ⟨"lock", scB, .derived 1024, .derived 1280⟩

/-- A direct permit justified only by a measured peak. -/
def measuredOnly : Permit := { good with peak := .measured 10 }

/-- Route 1 with a binding and one send-only wire. -/
def route (binding encoder : Entry) (allocating : List Actor) : Route :=
  { id := 1, native := false, declared := some .class2PermittedMiddleware,
    transport := (1, binding), wires := [⟨2, encoder, quiet, true, false⟩], allocating }

/-- A single shared record naming both actual participants with their combined demand. -/
def whole : Shared := ⟨"S", [scB, scE], .derived 2048, .derived 2560⟩

/-- A record accurate only about the binding, padded with a fictitious member. -/
def partialB : Shared := ⟨"S", [scB, scX], .derived 1152, .derived 1408⟩

/-- A record accurate only about the encoder, padded with another fictitious member. -/
def partialE : Shared := ⟨"S", [scE, scY], .derived 1152, .derived 1408⟩

-- Two different records named `S`, each accurate only about its citing part, are
-- refused by name; one record for both actual participants is admitted.
#guard partialB.covers scB && partialE.covers scE

#guard issues (route (part none (some partialB)) (part none (some partialE))
    [.binding 1, .encode 2])
  .eachPart = [⟨1, none, .sharedRecord "S"⟩]

#guard issues (route (part none (some whole)) (part none (some whole)) [.binding 1, .encode 2])
  .eachPart = []

-- A record listing a participant that never references it is refused too.
#guard issues (route (part none (some whole)) quiet [.binding 1]) .eachPart =
  [⟨1, none, .sharedRecord "S"⟩]

/-- A shared record covering only the binding. -/
def soloB : Shared := ⟨"S", [scB], .derived 1024, .derived 1280⟩

-- An unjustified direct permit is no longer masked by a valid shared reference.
#guard (soloB.covers scB && !matchesScope scB measuredOnly)

#guard issues (route (part (some measuredOnly) (some soloB)) quiet [.binding 1]) .eachPart =
  [⟨1, some (.binding 1), .permit⟩]

#guard issues (route (part (some good) (some soloB)) quiet [.binding 1]) .eachPart = []

#guard issues (route (part none (some soloB)) quiet [.binding 1]) .eachPart = []

-- A used part with no stated class leaves the maximum unavailable, so only the
-- attributed missing class is reported, with no spurious route-level mismatch.
#guard derived (route (part (some good) none none) quiet [.binding 1]) = .class1NoHeap

#guard derived? (route (part (some good) none none) quiet [.binding 1]) = none

#guard issues (route (part (some good) none none) quiet [.binding 1]) .eachPart =
  [⟨1, some (.binding 1), .missingClass⟩]

/-- The admitted base route. -/
def base : Route := route (part (some good) none) quiet [.binding 1]

-- A domain member absent from the route inventory is exposed as unresolved, so the
-- composition fails until the member resolves to an explicit part.
#guard exposures base ⟨[.binding 1, .encode 2, .provider 3], true⟩ = [.unresolved (.provider 3)]

#guard survives base ⟨[.binding 1, .encode 2], true⟩

#guard !survives base ⟨[.binding 1, .encode 2, .provider 3], true⟩

/-- Provider 3 with a non-waiting release policy at runtime and no mechanism of its own. -/
def provider3 : Entry :=
  { providerPolicy := some calm,
    declaration := { stated := some .class1NoHeap, policy := some calm } }

/-- A valid isolated release service. -/
def isolated (id : Nat) : Service :=
  ⟨id, .immediate, true, [.bounded, .releases, .transfers, .accounting, .health, .slots]⟩

/-- The runtime release key of provider 3. -/
def releaseKey : ScopeKey := ⟨.provider 3, .part, .release⟩

/-- Provider 3 at runtime, plus a startup-only disposition service 777 on the same provider. -/
def startupOnly : Route :=
  { base with
    providers := [(3, provider3)]
    setup := [{ actor := .provider 3, acquisition := calm, disposition := calm,
                service := some (isolated 777) }]
    guarantees := [⟨.provider 3, .part, .release, true, none⟩] }

-- Startup-only evidence never establishes the runtime release row; an explicit
-- runtime-scoped mechanism does, and a startup-scoped one does not.
#guard !keyEstablished startupOnly releaseKey

#guard issues startupOnly .eachPart = [⟨1, some (.provider 3), .conflict releaseKey⟩]

#guard keyEstablished startupOnly ⟨.provider 3, .startup, .release⟩

#guard keyEstablished { startupOnly with scopedMechanisms := [⟨.provider 3, .part, .release, 5⟩] }
  releaseKey

#guard !keyEstablished { startupOnly with
    scopedMechanisms := [⟨.provider 3, .startup, .release, 5⟩] }
  releaseKey

#guard keyEstablished { startupOnly with mechanisms := [⟨.provider 3, .release, 5⟩] } releaseKey

#guard !keyEstablished { startupOnly with mechanisms := [⟨.provider 3, .release, 5⟩] }
  ⟨.provider 3, .startup, .acquire⟩

/-- Acquisition required on the binding with no mechanism. -/
def acquireKey : ScopeKey := ⟨.binding 1, .part, .acquire⟩

/-- A route that both omits the binding's class and leaves required acquisition unestablished. -/
def hidden : Route :=
  { route (part (some good) none none) quiet [.binding 1] with
    guarantees := [⟨.binding 1, .part, .acquire, true, none⟩] }

/-- The refusal summary: issue count, diagnostic keys and diagnostic status triples. -/
def refusalSummary (r : Route) : Option (List Issue × List (ScopeKey × Bool × Bool × Bool)) :=
  match prepare r with
  | .ok _ => none
  | .error e => some (e.issues, e.diagnostic.map fun c =>
      (c.request.key, c.request.required, c.established, c.admitted))

-- `def~sdk-guarantee-scope-status~3`,
-- `req~sdk-heap-startup-report-guarantee-status~3`:
-- the caller receives the missing class and the conflict together, plus a `(true, false, false)`
-- diagnostic entry for the failing scope.
#guard refusalSummary hidden = some
  ([⟨1, some (.binding 1), .missingClass⟩, ⟨1, some (.binding 1), .conflict acquireKey⟩],
   [(acquireKey, true, false, false)])

-- `req~sdk-heap-startup-report-class2-permit~3`: the reported permit identity is the name with the
-- validated build, version/patch and configuration, keyed by part.
#guard (report? base).map (·.permits) =
  some [(.binding 1, ⟨"lock", "middleware", "1.0.2", "eight-peers"⟩)]

#guard (report? (route (part none (some whole)) (part none (some whole))
    [.binding 1, .encode 2])).map
  (·.permits) = some [(.binding 1, ⟨"S", "middleware", "1.0.2", "eight-peers"⟩),
    (.encode 2, ⟨"S", "middleware", "1.0.2", "eight-peers"⟩)]

/-- The admitted base route with acquisition required and recorded. -/
def demanded : Route :=
  { base with guarantees := [⟨.binding 1, .part, .acquire, true, none⟩],
              mechanisms := [⟨.binding 1, .acquire, 7⟩] }

-- `def~sdk-guarantee-scope-status~3`: a required established scope of an admitted route reports
-- `(true, true, true)`; an unrequested established scope reports `(false, true, false)`.
#guard (report? demanded).any fun rep => rep.scopes.any fun c =>
  c.request.key == acquireKey && c.request.required && c.established && c.admitted

#guard (report? { base with mechanisms := [⟨.binding 1, .acquire, 7⟩] }).any fun rep =>
  rep.scopes.any fun c =>
    c.request.key == acquireKey && !c.request.required && c.established && !c.admitted

#guard (prepare routeA).toOption.isSome

#guard (report? routeA).any (fun rep => !rep.exposure.isEmpty)

-- Alone, unused `.decode 2` on Route B is unresolved (fail closed).
#guard !resolved routeB (.decode 2) && !survives routeB claimWithCo

#guard exposures routeB claimWithCo = [.unresolved (.decode 2)]

-- With co-resident Route A in process 7, Route B's survival fails naming process 7 and trigger 41.
#guard !survivesIn routeB [routeA] claimWithCo

#guard exposuresIn routeB [routeA] claimWithCo = [.coresident 7 10 (.decode 2) (some 41)]

-- With conflicting co-residents A and A', ambiguity is also flagged.
#guard .ambiguous 7 (.decode 2) ∈ exposuresIn routeB [routeA, routeASafe] claimWithCo

-- With safe co-resident Route A', survival succeeds while `derived?` stays used-only.
#guard survivesIn routeB [routeASafe] claimWithCo && derived? routeB = some .class1NoHeap

-- Local-only SG1 control: Route B keeps local recovery `(true, true, true)` and local survival.
#guard (prepare routeBLocal).toOption.isSome &&
  survivesIn routeBLocal [routeA] ⟨[.binding 21, .encode 2], true⟩

-- Startup recovery checks allocations made by failure cleanup without conflating
-- acquisition-only or release-only queries.
/-- Startup source 5: recoverable acquisition, allocating cleanup with `processLoss=true`. -/
def badCleanupSite : SetupSite :=
  { actor := .source 5, acquisition := calm, disposition := terminating,
    dispositionAllocates := true }

/-- Startup source 5 with non-allocating failure cleanup (no exhaustion refusal needed). -/
def noAllocCleanupSite : SetupSite :=
  { actor := .source 5, acquisition := calm,
    disposition := { calm with exhaustion := none, processLoss := some true },
    dispositionAllocates := false }

/-- Startup source 5 whose acquisition waits while failure cleanup is immediate. -/
def slowAcqSite : SetupSite :=
  { actor := .source 5, acquisition := { calm with acquisition := .waits (some 1) none },
    disposition := calm, dispositionAllocates := false }

#guard !setupSupports ⟨.source 5, .startup, .recover, true, some 1⟩ badCleanupSite

#guard setupSupports ⟨.source 5, .startup, .acquire, true, some 1⟩ badCleanupSite

#guard setupSupports ⟨.source 5, .startup, .recover, true, some 1⟩ noAllocCleanupSite

#guard setupSupports ⟨.source 5, .startup, .release, true, some 1⟩ slowAcqSite

#guard !setupSupports ⟨.source 5, .startup, .acquire, true, some 1⟩ slowAcqSite

#guard (prepare (returnRoute [⟨.decode 2, .decoded, .cleanup, true, none⟩,
                              ⟨.decode 2, .decoded, .release, true, none⟩])).toOption.isSome

#guard !established (returnRoute []) ⟨.decode 2, .part, .release, true, some 1⟩

#guard !established (returnRoute []) ⟨.decode 2, .trigger 55, .release, true, some 1⟩

#guard !established (returnRoute []) ⟨.decode 2, .decoded, .acquire, true, some 1⟩

/-- Route 1 with an unused Class 2 decoder carrying the supplied permit. -/
def unusedDecRoute (p : Option Permit) : Route :=
  { id := 1, native := false, declared := some .class2PermittedMiddleware,
    transport := (1, part (some good) none),
    wires := [⟨2, quiet, part p none, true, false⟩],
    allocating := [.binding 1] }

/-- Route 1 with a used Class 1 encoder carrying an inapplicable permit. -/
def class1WithPermit : Route :=
  { id := 1, native := false, declared := some .class2PermittedMiddleware,
    transport := (1, part (some good) none),
    wires := [⟨2,
      { quiet with declaration := { quiet.declaration with permit := some measuredOnly } },
      quiet, true, false⟩],
    allocating := [.binding 1] }

#guard issues (unusedDecRoute none) .eachPart = []

#guard issues (unusedDecRoute (some validUnusedDec)) .eachPart = []

#guard issues (unusedDecRoute (some measuredOnly)) .eachPart = [⟨1, some (.decode 2), .permit⟩]

#guard issues (unusedDecRoute (some good)) .eachPart = [⟨1, some (.decode 2), .permit⟩]

#guard issues class1WithPermit .eachPart = [⟨1, some (.encode 2), .permit⟩]

-- Release-only dependencies retain their own wait and cleanup checks without inventing
-- allocation exhaustion. Reachable allocation in either phase is still checked.
private def recovery : Requirement := ⟨.source 5, .startup, .recover, true, some 1⟩

private def releaseOnly : SetupPath :=
  ⟨{ deferredReturn with policy :=
       { deferredReturn.policy with acquisition := .unsupported, exhaustion := none } }, .ending⟩

#guard let site := { noAllocCleanupSite with dispositionPaths := [releaseOnly] }
       setupSupports recovery site && !setupSupports { recovery with property := .release } site

#guard !setupSupports recovery
    { noAllocCleanupSite with dispositionPaths := [⟨termStep, .allocation⟩] } &&
  !setupSupports recovery { noAllocCleanupSite with acquisitionPaths := [⟨termStep, .both⟩] }

-- Only teardown dependencies affect destruction. Independent returns still affect the part.
private def coded (independent : Bool) : Route :=
  let e := { decWithReturn with
    teardown := .code calm
    teardownAllocates := false
    endings := if independent then [] else [⟨deferredReturn, .ending⟩]
    independentEndings := if independent then [⟨deferredReturn, .ending⟩] else [] }
  { returnRoute [⟨.decode 2, .decoded, .release, true, some 3⟩] with
    wires := [⟨2, quiet, e, false, true⟩] }

#guard (report? (coded false)).isNone && (report? (coded true)).isSome &&
  !established (coded true) ⟨.decode 2, .part, .release, true, some 3⟩ &&
  !established (coded true) ⟨.decode 2, .trigger 55, .release, true, some 3⟩

-- All citations of S must agree, including an unused direction. Omission remains permitted.
private def unusedShared (sh : Shared) : Route :=
  { unusedDecRoute none with wires := [⟨2, quiet, part none (some sh), true, false⟩] }

#guard let ghost := { scX with config := { tiny with build := "" }, paths := [] }
       let padded := { partialB with members := [scUnusedDec, ghost] }
       !padded.covers scUnusedDec && (prepare (unusedShared padded)).toOption.isNone

#guard let d := unusedShared ⟨"S", [scUnusedDec], .derived 1024, .derived 1280⟩
       (prepare d).toOption.isSome &&
         issues { d with transport := (1, part none (some soloB)) } .eachPart ==
           [⟨1, none, .sharedRecord "S"⟩]

-- Keep allocation and release evidence separate in both phases.
private def acquire5 : Requirement := { recovery with property := .acquire }

private def cleanup5 : Requirement := { recovery with property := .cleanup }

private def slow71 : Policy := { calm with acquisition := .waits (some 71) (some true) }

private def disposing (p : Policy) : SetupSite := { badCleanupSite with disposition := p }

-- A wait on the direct allocator or on any allocating edge fails.
#guard !setupSupports acquire5 (disposing slow71) &&
  setupSupports acquire5 { disposing slow71 with dispositionAllocates := false } &&
  setupSupports { acquire5 with property := .release } (disposing slow71)

#guard [SetupOp.allocation, .both, .ending].all fun op =>
  let dep : SetupPath := ⟨{ step with policy := slow71 }, op⟩
  let direct := disposing calm
  (setupSupports acquire5 { direct with dispositionPaths := [dep] } == (op == .ending)) &&
  (setupSupports acquire5 { direct with acquisitionPaths := [dep] } == (op == .ending))

#guard setupSupports recovery { disposing calm with dispositionPaths := [releaseOnly] }

-- Unknown or adverse evidence on either loss dimension defeats cleanup.
private def losses : List Policy :=
  [terminating, { calm with abnormalLoss := some true }, { calm with abnormalLoss := none },
    { calm with processLoss := none }]

#guard losses.all fun p =>
  !setupSupports cleanup5 (disposing p) &&
  setupSupports cleanup5 { disposing p with dispositionAllocates := false } &&
  [SetupOp.allocation, .both, .ending].all fun op =>
    let dep : SetupPath := ⟨{ termStep with policy := p }, op⟩
    setupSupports cleanup5 { disposing calm with dispositionPaths := [dep] } == (op == .ending)

#guard let p := { calm with exhaustion := none }
       let dep : SetupPath := ⟨{ step with policy := p }, .allocation⟩
       let s := { disposing p with dispositionPaths := [dep] }
       setupSupports cleanup5 s && !setupSupports recovery s

#guard setupSupports cleanup5 { disposing calm with acquisitionPaths := [⟨termStep, .allocation⟩] }
  && !setupSupports cleanup5 { disposing calm with acquisitionPaths := [⟨termStep, .both⟩] }

-- An independent return affects its trigger and part but never decoded destruction.
private def decodedClean : Requirement := ⟨.decode 2, .decoded, .cleanup, true, some 3⟩

private def destructorRoute (p : SetupPath) (independent : Bool := false) : Route :=
  let d : Entry := { decWithReturn with
    teardown := .code calm
    teardownAllocates := false
    endings := if independent then [] else [p]
    independentEndings := if independent then [p] else []
    declaration := { stated := some .class3SerializedAllocation,
                     domains := [(p.allocator, p.domain)], paths := [p.toPath] } }
  { returnRoute [decodedClean] with wires := [⟨2, quiet, d, false, true⟩] }

#guard losses.all fun p =>
  let dep : Path := { termStep with policy := p }
  let alt := destructorRoute dep true
  let direct := { quiet with
    teardown := Teardown.code p, teardownPaths := [dep], teardownAllocates := true }
  (report? (destructorRoute dep)).isNone &&
    (report? (destructorRoute ⟨dep, .allocation⟩)).isNone &&
    (report? (destructorRoute ⟨dep, .ending⟩)).isSome &&
    !destruction decodedClean direct &&
    destruction decodedClean { direct with teardownAllocates := false, teardownPaths := [] } &&
    (report? alt).isSome && !established alt { decodedClean with scope := .part } &&
    !established alt { decodedClean with scope := .trigger 41 }

#guard let safe : Path := { step with policy := { calm with exhaustion := none } }
       let exit : Path := { step with policy := { calm with cleanup := ⟨some false, some true⟩ } }
       (report? (destructorRoute safe)).isSome &&
         (report? (destructorRoute exit)).isNone &&
         (report? (destructorRoute ⟨exit, .ending⟩)).isNone

end Regression

end Heap

end Basics

end UPProtocol
