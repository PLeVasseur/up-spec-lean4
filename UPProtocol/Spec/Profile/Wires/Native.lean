import UPProtocol.Spec.Profile.Wires.Rpc
import UPProtocol.Spec.Wires.Lease
import UPProtocol.Spec.Wires.Native

/-!
# Profile native integrity setup, one ordered admission transition, value evidence and custody

Owns the Rust-profile native protection composition refinements above neutral
`UPProtocol.Spec.Wires.Native` and `UPProtocol.Spec.Wires.Lease`. One transition,
`assessRoute`, serves both access paths, so a lemma about the direct path and one about the copy
path describe the same verdicts:

1. Tie, raw membership, the separately judged clocks and protection (`Rpc.screen`). The time
   verdict is a delayed computation: a nonmember never evaluates it, and the report's `gates`
   trace is the trace of the gates actually entered.
2. Pre-acquisition admission on control data and metadata only (`precheck`): profile setup with
   its exact cause, the ordered encoding exits (an unprotected route compares the identifier
   once; a protected route carries the protection gate's verdict), legal non-null representable
   storage and ONE comparison of the outer extent `P` against the admitted set, classified as an
   `AdmittedExtent`. A refusal here reads no payload byte.
3. Direct route: judge the shared bytes in place. Copy route: one bounded copy pass into the
   checked private destination, then check 1 on the private copy (`privateAccessOK`: stable copy,
   complete extent, `A`-aligned destination), whose failure is its own post-copy outcome; then
   judge the private image only.
4. `judge`: the carried extent classification is consumed once (reading the copied header pair
   only when `P = E = H = 48`), then, on the Value branch only, writer before outer alignment,
   checked inner address, then the neutral wire check whose replay receipt is preserved on every
   judged or contended outcome. The judged packet is returned as `verified`.
5. The Value evidence gate runs before acceptance, so an incomplete Value is refused, charged
   once and recorded on the call instead of completing it. An accepted RPC completion is
   classified from the `verified` row alone, never from the original shared packet.

Effective integrity: the effective writer level is the minimum of the service's recorded level
and every capable writer's level, unknown when any of them is unknown (`effectiveWriter`). Both
the zero-copy demand refusal and direct-path eligibility use it; the neutral `Trust` record of a
direct path may only make the policy stricter and must agree with the port policy.

Raw image extraction is private: an `Acquired` image is indexed by the admitting profile
context, mode (and so tenure) and agreement, records the original writer, and exists only when
the full transition made its copy pass; a typed read requires an `ImageView`, which exists only
after successful Value validation of that image under the recorded writer. `receiveCopy`
returns the full transition report (client or replay update) together with the view, and
`readImageIn` resolves ownership through the current lease store. Custody history posts the
authoritative profile bin, bound to plan and route, at most once per frame.

## Main definitions

`NativeProfileRecord`, `PortPolicy`, `ProfileContext`, `effectiveWriter`,
`IntegritySetupCause`, `ProfileSetupIssue`, `setupNativeProfile`, `ProfileCounter`,
`ChargeDetail`, `ValueEvidence`, `EncodingExit`, `AdmittedExtent`, `AdmissionProbes`,
`ProfileReport`, `precheck`, `judge`, `privateAccessOK`, `assessRoute`, `assessProfile`,
`assessCopy`, `acquireCopy`, `ImageView`, `validateImage`, `installed`, `readImageIn`,
`receiveCopy`, `publishProfileValue`, `transitionCharge`, `ProfileCustodyHistory`.
Checked entry points against the live destination ledger and the peer ABI:
`transitionChecked`, `acquireCopyChecked`, `installAcquired`, `receiveCopyChecked` and the
lease-issuing `acquiredLease` / `receiveCopyIssued`.

## Main theorems

See `UPProtocol.Thm.Profile.Wires.Native`.

## up-spec References

* `safety/requirements/up-rust/up-l1/integrity/native-protection-composition.adoc`
  * `req~ssr-integrity-composition-value-branch-checks~2`
  * `req~ssr-integrity-composition-layout-abi~1`
  * `req~ssr-integrity-composition-abi-refused~1`
  * `req~ssr-integrity-composition-outer-address-checked~2`
  * `req~ssr-integrity-composition-outer-address-refused~1`
  * `req~ssr-integrity-composition-inner-address~1`
  * `req~ssr-integrity-composition-inner-address-numeric~1`
  * `req~ssr-integrity-composition-inner-address-checked-arithmetic~1`
* `safety/requirements/up-rust/up-l1/integrity/in-place-types.adoc`
* `safety/requirements/up-rust/up-l1/integrity/integrity-levels-and-views.adoc`
  * `def~ssr-integrity-level-order-and-effective-writer~1`, `req~ssr-integrity-unknown-below~1`
  * `req~ssr-integrity-lower-writer-refused~1`, `req~ssr-integrity-zero-copy~1`
  * `req~ssr-integrity-zero-copy-known-writer~1`
* `safety/requirements/up-rust/up-l1/integrity/copy-route-setup-and-heap.adoc`
  * `req~ssr-integrity-zero-copy-demand-refused~1`
  * `req~ssr-integrity-shared-state-default~2`, `req~ssr-integrity-two-way-port-refused~1`
* `safety/requirements/up-rust/up-l1/integrity/copy-route-acquisition.adoc`
  * `req~ssr-integrity-copy-acquire~2`, `req~ssr-integrity-copy-place-from-acquired~1`
  * `req~ssr-integrity-copy-after-admission~1`
  * `req~ssr-integrity-copy-checked-containment~1`
  * `req~ssr-integrity-copy-containment-checked-arithmetic~1`
* `safety/requirements/up-rust/up-l1/payload-paths/encoding-comparison.adoc`
  * `def~ssr-encoding-comparison-exits~2`
* `safety/requirements/up-rust/up-l1/wires/native.adoc`
  * `req~ssr-native-zero-size-domain-only~1`, `req~ssr-native-union-domain-only~1`
* `safety/requirements/up-rust/up-l1/wires/e2e-native-profile-v1.adoc`
  * `req~ssr-e2e-native-identifier-stated~1`, `req~ssr-e2e-native-identifier-equality~1`
  * `req~ssr-e2e-native-identifier-refused~1`
* `safety/requirements/up-rust/up-l1/runtime/bounded-work-and-waits.adoc`
* `up-l1/wires/native/in-place-and-bounds.adoc`
  * `req~wire-native-copy-route-control-acquired~2`
  * `req~wire-native-copy-route-containment-bounds-before-exposure~2`
* `safety/requirements/up-rust/up-l1/wires/e2e/receiving-slots-and-refusals.adoc`
-/

namespace UPProtocol.Profile.Wires.Native

open UPProtocol.Wires
open UPProtocol.Wires.E2E
open UPProtocol.Wires.Replay
open UPProtocol.Wires.Native
open UPProtocol.Profile.Wires.Rpc

/-- The profile name stated with the native composition. -/
def profileName : String := "up-rust-e2e-native-v1"

/-- The built-in private-use identifier of the native composition. It is stated by the wire,
but it is not exempt from deployment agreement. -/
def builtinIdentifier : Nat := 0xF0E2

/-- The Rust profile record a protected native route states at setup. The deployment's
`deployment.native` is the single authoritative agreement; `agreed`, when supplied, is an
auxiliary restatement that must equal it. -/
structure NativeProfileRecord where
  /-- Stated profile name. -/
  profile : String
  /-- Stated payload encoding identifier. -/
  identifier : Nat
  /-- Optional restatement of the deployment-agreed identifier; contradiction is refused. -/
  agreed : Option Nat := none
  deriving DecidableEq, Repr

/-- Whether the route's binaries all belong to the Rust-only native domain. -/
inductive NativeDomain where
  /-- Every binary sharing the agreement uses the element's Rust layout rules. -/
  | rustOnly
  /-- Some binary is outside the Rust-only native domain. -/
  | outside
  deriving DecidableEq, Repr

/-- Which way a binding's ports write shared state, as stated at setup. -/
inductive SharedState where
  /-- Shared state is written one way. -/
  | oneWay
  /-- Shared state is written both ways. -/
  | twoWay
  deriving DecidableEq, Repr

/-- Port integrity policy of the route, independent of the selected path. Levels are
`0` (QM), `1` (A), `2` (B), `3` (C) and `4` (D). -/
structure PortPolicy where
  /-- Receiving port integrity level. -/
  readerLevel : Nat
  /-- Level of the publishing writer, or `none` when unknown. -/
  writerLevel : Option Nat
  /-- Service's recorded level. -/
  serviceLevel : Nat
  /-- Stated shared-state direction; absence is treated as two-way. -/
  direction : Option SharedState
  /-- The reader demands a zero-copy view. -/
  demandsZeroCopy : Bool
  deriving DecidableEq, Repr

/-- Profile evidence beyond the neutral agreement. -/
structure ProfileContext where
  /-- Stated profile record. -/
  record : NativeProfileRecord
  /-- Native domain of the route's binaries. -/
  domain : NativeDomain
  /-- Port integrity policy. -/
  ports : PortPolicy
  /-- One past the largest representable address of the platform. -/
  addressLimit : Nat
  /-- Independent peer/route writer evidence for the Value branch after selection. -/
  peerWriter : Option Writer
  /-- Whether the service's recorded level is available; otherwise the effective writer level
  is unknown. -/
  serviceLevelKnown : Bool := true
  /-- Levels of every further writer able to modify the shared storage (`none` when unknown). -/
  otherWriters : List (Option Nat) := []
  /-- Binding layout for a shared frame. By default the payload immediately follows both
  record spans. An explicit offset allows padding and is checked against the same extent. -/
  sharedPayloadOffset : Option Nat := none
  deriving DecidableEq, Repr

/-- The highest declared integrity level (D). -/
def maxLevel : Nat := 4

/-- A level is one of the five declared levels QM, A, B, C and D. -/
def levelDeclared (l : Nat) : Bool := decide (l ≤ maxLevel)

/-- Every writer able to modify the route's shared storage. -/
def capableWriters (ctx : ProfileContext) : List (Option Nat) :=
  ctx.ports.writerLevel :: ctx.otherWriters

/-- Minimum of two levels, unknown when either is unknown. -/
def minKnown : Option Nat → Option Nat → Option Nat
  | some x, some y => some (min x y)
  | _, _ => none

/-- The effective writer level: the lowest of the service's recorded level and every capable
writer's level, unknown when the service level or any writer level is unknown. -/
def effectiveWriter (ctx : ProfileContext) : Option Nat :=
  (capableWriters ctx).foldl minKnown
    (if ctx.serviceLevelKnown then some ctx.ports.serviceLevel else none)

/-- The first stated level outside the five declared levels, if any. -/
def undeclaredLevel (ctx : ProfileContext) : Option Nat :=
  ([ctx.ports.readerLevel, ctx.ports.serviceLevel] ++ (capableWriters ctx).filterMap id).find?
    (fun l => !levelDeclared l)

/-- Detailed profile setup failure causes. -/
inductive IntegritySetupCause where
  /-- Neutral native layout, identifier, extent or span release check failed. -/
  | core (issue : SetupIssue)
  /-- Zero-size or union type outside the Rust-only native domain. -/
  | domainExcluded (zeroSize union : Bool)
  /-- The stated profile name is not the Rust native profile. -/
  | profileName (stated : String)
  /-- The stated identifier is outside `0xF000` through `0xFFFE`. -/
  | identifierRange (stated : Nat)
  /-- The deployment has agreed the stated identifier for nothing (built-in included). -/
  | identifierUnagreed (stated : Nat)
  /-- The record's auxiliary agreed identifier contradicts `deployment.native`. -/
  | agreedConflict (stated : Nat) (agreed : Option Nat)
  /-- The stated identifier differs from the native agreement's. -/
  | identifierMismatch (stated agreed : Nat)
  /-- A stated integrity level is none of the five declared levels. -/
  | levelUndeclared (level : Nat)
  /-- A reader demanding zero-copy on a crossing or unknown-level route. -/
  | zeroCopyDemandRefused (readerLevel : Nat) (writerLevel : Option Nat)
  /-- On two-way shared state, a port level differs from the service level. -/
  | twoWayPortLevel (readerLevel : Nat) (writerLevel : Option Nat) (serviceLevel : Nat)
  /-- Direct sharing requires a known effective writer integrity level. -/
  | unknownDirectWriter (readerLevel : Nat)
  /-- Known effective direct writer level is strictly below reader level. -/
  | insufficientDirectWriter (readerLevel writerLevel : Nat)
  /-- Bilateral direct service requires writer, reader and service levels to agree. -/
  | bilateralLevelMismatch (readerLevel writerLevel serviceLevel : Nat)
  /-- The direct path's trust record contradicts the port policy. -/
  | trustInconsistent
  /-- Copy path destination is not privately reserved at setup. -/
  | copyUnreserved
  /-- Copy path lacks a race-free stable copy mechanism. -/
  | copyMechanismUnstable
  /-- Copy path destination is the null address. -/
  | copyNullDestination
  /-- Copy path reserved area exceeds the platform address space. -/
  | addressRange (limit : Nat)
  /-- Copy path destination address is not aligned to the native type. -/
  | copyMisaligned (destination alignment : Nat)
  /-- Copy path reserved capacity is smaller than the required extent. -/
  | copyCapacityInsufficient (capacity required : Nat)
  deriving DecidableEq, Repr

/-- Named profile setup issue preserving route, native type and integrity diagnostics. -/
structure ProfileSetupIssue where
  /-- Affected route name. -/
  route : String
  /-- Affected native type. -/
  typeID : String
  /-- Detailed failure cause. -/
  cause : IntegritySetupCause
  deriving DecidableEq, Repr

/-- Whether a layout declares a union anywhere. -/
def hasUnion : Layout → Bool
  | .empty | .scalar _ _ _ => false
  | .field _ _ _ _ child => hasUnion child
  | .pair a b => hasUnion a || hasUnion b
  | .union _ _ => true

/-- Whether the deployment has agreed an identifier for anything. -/
def deploymentAgrees (a : Agreement) (id : Nat) : Bool :=
  a.deployment.native == some id || (a.deployment.serialized.map Prod.fst).contains id

/-- Treat missing directions and any bilateral declaration conservatively. -/
def twoWay (ctx : ProfileContext) (a : Agreement) : Bool :=
  ctx.ports.direction != some .oneWay || match a.path with
    | .direct t => t.bilateral
    | .copy .. => a.copyService.isSome

/-- Profile checks beyond the neutral base, in order: the Rust-only domain for zero-size and
union types, the stated profile record of a protected route (name, private-use range,
deployment agreement of the identifier with no built-in exemption, no contradicting auxiliary
record, equality with the native agreement) and the port policy (declared levels, zero-copy
demand on a crossing or unknown effective level, two-way level equality of every port). -/
def recordChecks (ctx : ProfileContext) (a : Agreement) (h : Nat) :
    Option IntegritySetupCause :=
  let zero := decide (a.expected.size = 0)
  let union := hasUnion a.expected.layout
  let eff := effectiveWriter ctx
  let crossing := eff.all (fun w => w < ctx.ports.readerLevel)
  if (zero || union) && ctx.domain != .rustOnly then some (.domainExcluded zero union)
  else if h ≠ 0 && ctx.record.profile != profileName then
    some (.profileName ctx.record.profile)
  else if h ≠ 0 && !decide (0xf000 ≤ ctx.record.identifier ∧ ctx.record.identifier ≤ 0xfffe)
    then some (.identifierRange ctx.record.identifier)
  else if h ≠ 0 && !deploymentAgrees a ctx.record.identifier then
    some (.identifierUnagreed ctx.record.identifier)
  else if h ≠ 0 && ctx.record.agreed.any (fun x => a.deployment.native != some x) then
    some (.agreedConflict ctx.record.identifier ctx.record.agreed)
  else if h ≠ 0 && ctx.record.identifier != a.encoding then
    some (.identifierMismatch ctx.record.identifier a.encoding)
  else match undeclaredLevel ctx with
    | some l => some (.levelUndeclared l)
    | none =>
      if ctx.ports.demandsZeroCopy && crossing then
        some (.zeroCopyDemandRefused ctx.ports.readerLevel eff)
      else if twoWay ctx a && (!ctx.serviceLevelKnown ||
          ctx.ports.readerLevel != ctx.ports.serviceLevel ||
          (capableWriters ctx).any (· != some ctx.ports.serviceLevel)) then
        some (.twoWayPortLevel ctx.ports.readerLevel ctx.ports.writerLevel
          ctx.ports.serviceLevel)
      else none

/-- Path eligibility. Direct: the effective writer level, reduced further by the trust record,
is known and at or above the reader's level; bilateral (or two-way) service has equal levels;
and the trust record agrees with the port policy. Copy: a reserved, stable, non-null,
representable, aligned and large enough private destination. -/
def pathChecks (ctx : ProfileContext) (a : Agreement) (h : Nat) :
    Option IntegritySetupCause :=
  match a.path with
  | .direct t =>
    let reader := max ctx.ports.readerLevel t.readerLevel
    match minKnown (minKnown (effectiveWriter ctx) t.writerLevel) (some t.serviceLevel) with
    | none => some (.unknownDirectWriter reader)
    | some w =>
      if w < reader then some (.insufficientDirectWriter reader w)
      else if twoWay ctx a &&
          (t.writerLevel != some t.readerLevel || t.readerLevel != t.serviceLevel) then
        some (.bilateralLevelMismatch t.readerLevel (t.writerLevel.getD w) t.serviceLevel)
      else if t.writerLevel != ctx.ports.writerLevel || t.readerLevel != ctx.ports.readerLevel ||
          t.serviceLevel != ctx.ports.serviceLevel then some .trustInconsistent
      else none
  | .copy dest cap reserved stable =>
    if !reserved then some .copyUnreserved
    else if !stable then some .copyMechanismUnstable
    else if dest = 0 then some .copyNullDestination
    else if dest ≥ ctx.addressLimit ∨ dest + cap > ctx.addressLimit
      then some (.addressRange ctx.addressLimit)
    else if a.copyService.any (fun p => p != (ctx.ports.readerLevel, ctx.ports.serviceLevel))
      then some .trustInconsistent
    else if dest % a.expected.alignment ≠ 0 then
      some (.copyMisaligned dest a.expected.alignment)
    else if cap < extent a h then some (.copyCapacityInsufficient cap (extent a h))
    else none

/-- Validate neutral setup, the profile record and port policy, and the path BEFORE enabling
the agreement, naming the exact cause. -/
def setupNativeProfile (ctx : ProfileContext) (a : Agreement) (h : Nat) :
    Option ProfileSetupIssue :=
  let bad := fun c => ProfileSetupIssue.mk a.route a.expected.typeID c
  match Native.setup a h with
  | some iss =>
    if iss.cause = .path then some (bad ((pathChecks ctx a h).getD (.core iss)))
    else some (bad (.core iss))
  | none =>
    match recordChecks ctx a h with
    | some c => some (bad c)
    | none => (pathChecks ctx a h).map bad

/-- Neutral setup label for a detailed profile setup cause: the neutral issue itself, or the
nearest neutral class. The exact cause travels separately in the report. -/
def setupRefusal (iss : ProfileSetupIssue) : Refusal :=
  match iss.cause with
  | .core i => .setup i
  | .domainExcluded _ _ => .setup ⟨iss.route, iss.typeID, .layout⟩
  | .profileName _ | .identifierRange _ | .identifierUnagreed _ | .agreedConflict _ _
  | .identifierMismatch _ _ =>
    .setup ⟨iss.route, iss.typeID, .identifier⟩
  | _ => .setup ⟨iss.route, iss.typeID, .path⟩

/-- Profile-level native refusal counters routing access, extent and address failures to
`nativeShape`, and writer identity/ABI failures to `nativeAgreement`. -/
inductive ProfileCounter where
  /-- Pre-substitution sender membership refusal. -/
  | membership
  /-- Missing protection header or wrong outer encoding. -/
  | unprotected
  /-- Wire integrity, replay, echo or status refusal. -/
  | e2e
  /-- Access, initialization, extent, alignment or missing Value evidence refusal. -/
  | nativeShape
  /-- Writer identity, layout, ABI or generation mismatch. -/
  | nativeAgreement
  /-- Other setup, metadata, encoding, missing-payload or deadline refusal. -/
  | other (why : Refusal)
  deriving DecidableEq, Repr

/-- Map every native refusal to its profile counter bin. Both `.storage` and
`.length` debit `.nativeShape`; `.writer` debits `.nativeAgreement`. -/
def profileCounterFor : Refusal → ProfileCounter
  | .membership => .membership
  | .unprotected => .unprotected
  | .wire _ | .replay _ | .misaddressed | .stale | .wrongCall | .outerStatus => .e2e
  | .storage | .length => .nativeShape
  | .writer => .nativeAgreement
  | why => .other why

/-- Profile charge recording route name, refusal cause, unified counter bin and owner
transfer, including for `.plain` native routes. -/
structure ChargeDetail where
  /-- Route identifier (works for plain and protected routes alike). -/
  route : String
  /-- Exact refusal cause. -/
  cause : Refusal
  /-- Unified profile counter bin. -/
  counter : ProfileCounter
  /-- Single debit count. -/
  count : Nat := 1
  /-- Whole-frame deferred owner disposition. -/
  owner : UPProtocol.Wires.Rpc.Owner := .deferred
  deriving DecidableEq, Repr

/-- Separate evidence of each required Value-branch check. -/
structure ValueEvidence where
  /-- Legal stable access and copy-destination preflight passed. -/
  accessChecked : Bool := false
  /-- Non-null storage with checked, representable inner address. -/
  addressChecked : Bool := false
  /-- Extent and branch selector passed. -/
  extentChecked : Bool := false
  /-- Writer identity, ABI and generation passed. -/
  writerChecked : Bool := false
  /-- Outer and inner value alignment passed. -/
  alignmentChecked : Bool := false
  /-- Static path eligibility and runtime disjointness passed. -/
  pathChecked : Bool := false
  deriving DecidableEq, Repr

/-- True iff every required Value-branch check succeeded. -/
def ValueEvidence.complete (ev : ValueEvidence) : Bool :=
  ev.accessChecked && ev.addressChecked && ev.extentChecked && ev.writerChecked &&
    ev.alignmentChecked && ev.pathChecked

/-- The ordered encoding-comparison exit of an admitted frame, decided once on acquired
metadata: an absent payload (Exit 2 on a protected route, Exit 4 on an unprotected one), an
undeclared identifier (Exit 2 protected, Exit 6 unprotected), or a match (Exit 5). -/
inductive EncodingExit where
  /-- No payload: no identifier comparison is made. -/
  | absent
  /-- A present payload with another identifier. -/
  | mismatch
  /-- A present payload with the route's identifier, reaching native payload admission. -/
  | matched
  deriving DecidableEq, Repr

/-- Classify the acquired metadata against the route's identifier. -/
def encodingExit (a : Agreement) (pkt : UPProtocol.Wires.Rpc.Packet) : EncodingExit :=
  if !pkt.present then .absent
  else if pkt.encoding != a.encoding then .mismatch
  else .matched

/-- A protected ingress always carries checked setup and a bounded slot history. -/
inductive ProfileMode where
  /-- No replay slot. -/
  | plain
  /-- Checked topic or request receiver. -/
  | ingress (t : RustTable)
  /-- Protected response with outer tenure evidence. -/
  | reply (c : UPProtocol.Wires.Rpc.Client) (tie : ResponseTie)

/-- Projection for neutral header geometry and extent classification. -/
def ProfileMode.core : ProfileMode → Mode
  | .plain => .plain
  | .ingress t => .ingress t.table
  | .reply c t => .reply c t.observed

/-- A plan is present exactly on protected routes. -/
def ProfileMode.plan : ProfileMode → Option Plan
  | .plain => none
  | .ingress t => some t.table.plan
  | .reply c _ => some c.plan

/-- The payload extent admitted for this mode, decided from the length alone, before any
payload byte is read. -/
def admittedLength (m : ProfileMode) (a : Agreement) (n : Nat) : Bool :=
  (admittedExtent m.core a n).isSome

/-- Counts of the separate admission comparisons, kept apart from copy passes and from the
independent wire checks. -/
structure AdmissionProbes where
  /-- Numeric payload-identifier comparisons made by native admission. -/
  encodingComparisons : Nat := 0
  /-- Comparisons of the outer extent `P` against the admitted set. -/
  extentComparisons : Nat := 0
  /-- Post-copy check-1 evaluations on the private copy. -/
  privateAccessChecks : Nat := 0
  /-- Writer layout/ABI comparisons: one on acquired metadata for a definite Value, one at
  check 4 for an equal-extent Value, none on a header-only frame. -/
  writerComparisons : Nat := 0
  /-- Separate check of peer agreement after selection of a Value. -/
  peerComparisons : Nat := 0
  /-- All payload passes, including header-only and ambiguous extents. -/
  payloadCopies : Nat := 0
  /-- Invocations of the independent wire stage. -/
  wireInvocations : Nat := 0
  /-- Private header staging reads selecting the equal-extent (`E = H`) branch on a copy route. -/
  headerStaging : Nat := 0
  /-- Post-admission copies of a definite Value's payload on a copy route. -/
  valuePayloadCopies : Nat := 0
  deriving DecidableEq, Repr

/-- End of the shared record area, from binding layout spans, independent of record contents. -/
def recordEnd (control metadata : Span) : Nat :=
  max (control.offset + control.size) (metadata.offset + metadata.size)

/-- Physical payload interval. Owned payload storage starts at offset zero in its allocation.
A shared layout places the payload after the records, with optional binding-defined padding.
Length is the acquired physical length. Natural arithmetic cannot wrap past either limit. -/
def payloadContained (ctx : ProfileContext) (f : Frame) : Bool :=
  let n := f.packet.bytes.length
  let fits := decide (n ≤ f.capacity)
  match f.records with
  | .owned => fits
  | .acquired enclosing c m _ _ _ _ =>
    let start := ctx.sharedPayloadOffset.getD (recordEnd c m)
    fits && decide (recordEnd c m ≤ start ∧ start + n ≤ enclosing ∧ enclosing ≤ ctx.addressLimit ∧
      start ≤ f.base ∧ f.base - start + enclosing ≤ ctx.addressLimit)

/-- Exclude the complete acquired allocation, including records and unused capacity. -/
def backingFree (ctx : ProfileContext) (f : Frame) (addr cap : Nat) : Bool :=
  match f.records with
  | .owned => decide (addr + cap ≤ f.base ∨ f.base + f.capacity ≤ addr)
  | .acquired enclosing c m _ _ _ _ =>
    let off := ctx.sharedPayloadOffset.getD (recordEnd c m)
    decide (off ≤ f.base ∧ addr ≠ f.base - off ∧
      (addr + cap ≤ f.base ∨ f.base + f.capacity ≤ addr) ∧
      (addr + cap ≤ f.base - off ∨ f.base - off + enclosing ≤ addr))

/-- Legal stable byte access on control data only. The source allocation is non-null, fits the
platform address space and holds the initialized frame; on `.copy` paths the private
destination is reserved, stable, non-null, representable, large enough and disjoint. Its
`A`-alignment belongs to check 1 on the private copy (`privateAccessOK`). -/
def legalAccessOK (ctx : ProfileContext) (a : Agreement) (f : Frame) : Bool :=
  let n := f.packet.bytes.length
  let baseOK := payloadContained ctx f &&
    decide (f.base ≠ 0 ∧ f.base < ctx.addressLimit ∧ f.base + f.capacity ≤ ctx.addressLimit ∧
      n ≤ f.initialized)
  match a.path with
  | .direct _ => f.exclusive && baseOK
  | .copy addr cap reserved stable =>
    baseOK && reserved && stable &&
      decide (addr ≠ 0 ∧ addr < ctx.addressLimit ∧ addr + cap ≤ ctx.addressLimit ∧
        addr ≠ f.base ∧ n ≤ cap) && backingFree ctx f addr cap

/-- Full profile native report carrying verified shape, explicit `ValueEvidence`, unified
`ChargeDetail`, any exact setup cause, the preserved replay receipt, the arbitrated client
update, the verified row, the entered gates and the admission probes. -/
structure ProfileReport where
  /-- Exact failure or verified shape. -/
  outcome : Except Refusal Shape
  /-- Per-check value evidence collected along the admission path. -/
  evidence : ValueEvidence := {}
  /-- Unified profile charge (including for plain native routes). -/
  charge : Option ChargeDetail := none
  /-- A failed tie belongs to execution and never produces a frame charge. -/
  tieDebit : Option TieRefusal := none
  /-- Exact profile setup cause behind a setup refusal. -/
  setupIssue : Option ProfileSetupIssue := none
  /-- Replay receipt on protected ingress, preserved on every judged or contended outcome. -/
  update : Option Replay.Receipt := none
  /-- Arbitrated client state on protected responses. -/
  client : Option UPProtocol.Wires.Rpc.Update := none
  /-- Accepted RPC outcome. -/
  completion : Option (UPProtocol.Wires.Rpc.Outcome Shape) := none
  /-- The judged packet (private image on a copy route) whose wire check accepted it. -/
  verified : Option UPProtocol.Wires.Rpc.Packet := none
  /-- Common gates actually entered. -/
  gates : List UPProtocol.Wires.Rpc.Gate := []
  /-- Separate admission comparison counts. -/
  probes : AdmissionProbes := {}

/-- Construct a profile rejection carrying its unified `ChargeDetail`. -/
def profileReject (route : String) (why : Refusal) (ev : ValueEvidence := {}) :
    ProfileReport :=
  { outcome := .error why
    evidence := ev
    charge := some ⟨route, why, profileCounterFor why, 1, .deferred⟩ }

/-- The admission probes of a frame that passed `precheck`: one identifier comparison on an
unprotected route (the protected route carries the protection gate's verdict) and one extent
comparison. -/
def admissionProbes (m : ProfileMode) : AdmissionProbes :=
  { encodingComparisons := if header m.core = 0 then 1 else 0, extentComparisons := 1 }

/-- The encoding exit judged by native admission: an unprotected route classifies its acquired
metadata once; a protected route carries the protection gate's verdict (`.matched`). -/
def admissionExit (m : ProfileMode) (a : Agreement) (pkt : UPProtocol.Wires.Rpc.Packet)
    : EncodingExit :=
  if header m.core = 0 then encodingExit a pkt else .matched

/-- Pre-acquisition admission on control data and metadata only: profile setup (with its exact
cause), the encoding exit of an unprotected route matched ONCE, legal non-null representable
access, one comparison of the admitted extent, and, on a definite Value only, the writer layout,
ABI and generation comparison on acquired metadata
(`req~wire-native-copy-route-identity-validation-before-exposure~3`). A refusal here reads and
copies no payload byte; success carries the extent classification, and a carried `.value`
classification certifies the writer comparison passed. A provisional header-only or
equal-extent response makes no writer comparison here. -/
def precheck (ctx : ProfileContext) (m : ProfileMode) (a : Agreement) (f : Frame) :
    Except ProfileReport AdmittedExtent :=
  match setupNativeProfile ctx a (header m.core) with
  | some iss => .error {profileReject a.route (setupRefusal iss) with setupIssue := some iss}
  | none =>
    let enc := if header m.core = 0 then 1 else 0
    match admissionExit m a f.packet with
    | .absent => .error (profileReject a.route .missingPayload)
    | .mismatch =>
      .error {profileReject a.route .encoding with probes := {encodingComparisons := 1}}
    | .matched =>
      if !legalAccessOK ctx a f then
        .error {profileReject a.route .storage with probes := {encodingComparisons := enc}}
      else match admittedExtent m.core a f.packet.bytes.length with
        | none =>
          .error {profileReject a.route .length {accessChecked := true, pathChecked := true} with
            probes := {encodingComparisons := enc, extentComparisons := 1}}
        | some .value =>
          if !f.writer.any (matchesWriter a) then
            let ev : ValueEvidence :=
              { accessChecked := true, pathChecked := true, extentChecked := true }
            let probes : AdmissionProbes :=
              { encodingComparisons := enc, extentComparisons := 1, writerComparisons := 1 }
            .error {profileReject a.route .writer ev with probes}
          else .ok .value
        | some x => .ok x

/-- The wire stage on the judged bytes: the neutral protected ingress (whose receipt is kept on
every judged or contended refusal) or the independent reply wire check. An accepted stage
returns the judged packet as `verified`. -/
def wireStage (m : ProfileMode) (a : Agreement) (pkt : UPProtocol.Wires.Rpc.Packet)
    (ev : ValueEvidence) (route : String) : ProfileReport :=
  match m with
  | .plain =>
    { outcome := .ok .plainValue, evidence := ev, verified := some pkt,
      probes := {wireInvocations := 1} }
  | .ingress t =>
    let r := Native.ingress t.table a pkt
    match r.outcome with
    | .error why =>
      { profileReject route why ev with update := r.update, probes := {wireInvocations := 1} }
    | .ok shape =>
      { outcome := .ok shape, evidence := ev, update := r.update, verified := some pkt,
        probes := {wireInvocations := 1} }
  | .reply c _ =>
    let r := Native.verifyReplyWire c a pkt
    match r.outcome with
    | .error why => { profileReject route why ev with probes := {wireInvocations := 1} }
    | .ok shape =>
      { outcome := .ok shape, evidence := ev, verified := some pkt,
        probes := {wireInvocations := 1} }

/-- Judge admitted bytes at a storage address, after admission and check 1: the carried extent
classification is consumed once to select the branch; on the Value branch only, writer FIRST,
then outer `A`-alignment, then the checked non-null representable inner address; then the wire
stage. `carried` is the definite-Value writer evidence established on acquired metadata before
the copy: check 4 then consumes it without repeating the comparison; otherwise (an
equal-extent Value selected from the private header) the comparison runs here, once. It reads
only the given bytes, never the shared source. -/
def judge (ctx : ProfileContext) (m : ProfileMode) (a : Agreement) (x : AdmittedExtent)
    (control : UPProtocol.Wires.Rpc.Packet) (bytes : Bytes) (address : Nat)
    (writer : Option Writer) (carried : Bool := false) : ProfileReport :=
  let h := header m.core
  let ev2 : ValueEvidence := { accessChecked := true, pathChecked := true, extentChecked := true }
  match x.branch bytes with
  | .headerOnly => wireStage m a {control with bytes} ev2 a.route
  | .value =>
    let compared := if carried then 0 else 1
    if !(carried || writer.any (matchesWriter a)) then
      { profileReject a.route .writer ev2 with probes := {writerComparisons := compared} }
    else if !ctx.peerWriter.any (matchesWriter a) then
      { profileReject a.route .writer ev2 with
        probes := {writerComparisons := compared, peerComparisons := 1} }
    else
      let ev3 := { ev2 with writerChecked := true }
      if address % a.expected.alignment ≠ 0 then
        { profileReject a.route .storage ev3 with
           probes := {writerComparisons := compared, peerComparisons := 1} }
      else if decide (address = 0) || decide ((address + offset a h) % a.expected.alignment ≠ 0) ||
          decide (ctx.addressLimit ≤ address + offset a h) ||
          decide (ctx.addressLimit < address + extent a h) then
        { profileReject a.route .storage ev3 with
           probes := {writerComparisons := compared, peerComparisons := 1} }
      else
        let r := wireStage m a {control with bytes}
          { ev3 with addressChecked := true, alignmentChecked := true } a.route
        { r with probes := { r.probes with writerComparisons := compared, peerComparisons := 1 } }

/-- The Value evidence gate before acceptance: a Value shape with any missing check, or an
accepted shape without its verified row, becomes one `.storage` (`.nativeShape`) refusal,
keeping its replay receipt. -/
def gate (route : String) (r : ProfileReport) : ProfileReport :=
  match r.outcome with
  | .ok shape =>
    if (shape.value && !r.evidence.complete) || r.verified.isNone then
      { profileReject route .storage r.evidence with update := r.update, probes := r.probes }
    else r
  | .error _ => r

/-- What the copy mechanism observed for one pass: a stable completed copy, or an unstable one
(for example a torn read detected by a fault-injection hook). -/
inductive CopyObservation where
  /-- The copy completed stably. -/
  | stable
  /-- The copy was not stable. -/
  | unstable
  deriving DecidableEq, Repr

/-- Check 1 on the private copy: the copy was stable, holds exactly the admitted `P` bytes and
sits at an `A`-aligned destination. -/
def privateAccessOK (a : Agreement) (dest : Nat) (image : Bytes) (n : Nat)
    (copy : CopyObservation) : Bool :=
  copy == .stable && image.length == n && dest % a.expected.alignment == 0

/-- Copy-route body after the single copy pass: check 1 on the private copy, whose failure is
the distinct post-copy unstable-access outcome, then the judgement of the private image. -/
def admitCopy (ctx : ProfileContext) (m : ProfileMode) (a : Agreement) (x : AdmittedExtent)
    (control : UPProtocol.Wires.Rpc.Packet) (image : Bytes) (dest : Nat) (writer : Option Writer)
    (copy : CopyObservation) (n : Nat) (carried : Bool := false) : ProfileReport :=
  if !privateAccessOK a dest image n copy then
    profileReject a.route .storage { pathChecked := true, extentChecked := true }
  else gate a.route (judge ctx m a x control image dest writer carried)

/-- The private image made by the single copy pass of an admitted copy-route frame, with the
acquired control data, the checked destination, the carried extent classification and writer
evidence, and the source storage identity. -/
structure Image where
  /-- Control data and metadata as acquired; its byte field is unused. -/
  control : UPProtocol.Wires.Rpc.Packet
  /-- Immutable private image of the payload, made once from the source. -/
  image : Bytes
  /-- Checked, setup-reserved private destination address. -/
  address : Nat
  /-- The admitted outer extent `P`, compared once before the copy. -/
  outer : Nat
  /-- Its carried classification. -/
  extent : AdmittedExtent
  /-- Writer evidence recorded at acquisition. -/
  writer : Option Writer
  /-- The definite-Value writer comparison already passed on acquired metadata. -/
  writerChecked : Bool
  /-- Source allocation identity. -/
  base : Nat
  /-- Storage tenure of the source. -/
  generation : Nat
  /-- Copy observation of the single pass. -/
  copy : CopyObservation
  deriving DecidableEq, Repr

/-- The single profile transition record: the report, the explicit trace of shared-source copy
passes (each entry is the number of bytes read by one pass) and the private image when the copy
pass was made. Every projection (`admitted`, `assessRoute`, `acquireCopy`, `receiveCopy`) reads
this one record. -/
structure Transition where
  /-- Report of the transition, including any replay receipt or client update. -/
  report : ProfileReport
  /-- Shared-source copy passes. -/
  trace : List Nat := []
  /-- The private image, present exactly when the copy pass was made. -/
  image : Option Image := none

/-- Admission probes after a passed pre-acquisition check, merged with the probes the judgement
recorded: the identifier and extent comparisons, the carried definite-Value writer comparison,
and on a copy route the check-1 evaluation, header staging or Value payload copy. -/
def mergeProbes (m : ProfileMode) (x : AdmittedExtent) (copyRoute : Bool) (p : AdmissionProbes) :
    AdmissionProbes :=
  { p with
    encodingComparisons := (admissionProbes m).encodingComparisons
    extentComparisons := 1
    writerComparisons := p.writerComparisons + (if x = .value then 1 else 0)
    payloadCopies := if copyRoute then 1 else 0
    privateAccessChecks := if copyRoute then 1 else 0
    headerStaging := if copyRoute && x == .tie then 1 else 0
    valuePayloadCopies := if copyRoute && x == .value then 1 else 0 }

/-- Admission body after the common gates, as one transition record. The direct route reads in
place and makes no copy; the copy route makes one bounded pass after the pre-acquisition
admission (definite-Value writer identity included) and judges only the private image, carrying
the definite-Value writer evidence into check 4. -/
def admitFrame (ctx : ProfileContext) (m : ProfileMode) (a : Agreement) (f : Frame)
    (copy : CopyObservation := .stable) : Transition :=
  match precheck ctx m a f with
  | .error rej => { report := rej }
  | .ok x =>
    let carried := x == .value
    match a.path with
    | .direct _ =>
      let r := gate a.route (judge ctx m a x f.packet f.packet.bytes f.base f.writer carried)
      { report := { r with probes := mergeProbes m x false r.probes } }
    | .copy dest _ _ _ =>
      let img : Image := ⟨{ f.packet with bytes := [] }, f.packet.bytes, dest,
        f.packet.bytes.length, x, f.writer, carried, f.base, f.generation, copy⟩
      let r := admitCopy ctx m a x img.control img.image dest f.writer copy img.outer carried
      { report := { r with probes := mergeProbes m x true r.probes }, trace := [img.image.length],
        image := some img }

/-! ### Checked admission: peer ABI and copy destination before the copy

`admitFrame` copies a definite Value before `judge` compares the independent peer fingerprint,
so a frame refused for a missing or mismatched peer ABI still costs one private copy pass. The
checked chain compares the peer fingerprint on acquired metadata, right after the carried
definite-Value writer comparison and before any payload byte is read or copied, and carries the
verdict into judgement so the comparison runs once. On a copy route it also refuses, before the
copy, a frame whose setup-fixed destination overlaps a live (held or deferred) copy lease.
The pre-copy peer refusal is scoped to a definite Value (`precheck … = .ok .value`). An
equal-extent response (`P = E = H = 48`, classification `.tie`) is a Value only once its private
header selects the Value branch, so on a copy route it stages that `H`-byte header in one pass
before judgement compares the peer fingerprint; such a refusal records that single header pass
and exposes no view. -/

/-- `judge` with the definite-Value peer comparison optionally carried from acquired metadata:
with `peerCarried` the comparison already passed before the copy and is not repeated (the one
carried comparison is still recorded). Without it this is exactly `judge`. -/
def judgeChecked (ctx : ProfileContext) (m : ProfileMode) (a : Agreement) (x : AdmittedExtent)
    (control : UPProtocol.Wires.Rpc.Packet) (bytes : Bytes) (address : Nat)
    (writer : Option Writer) (carried peerCarried : Bool) : ProfileReport :=
  let h := header m.core
  let ev2 : ValueEvidence := { accessChecked := true, pathChecked := true, extentChecked := true }
  match x.branch bytes with
  | .headerOnly => wireStage m a {control with bytes} ev2 a.route
  | .value =>
    let compared := if carried then 0 else 1
    if !(carried || writer.any (matchesWriter a)) then
      { profileReject a.route .writer ev2 with probes := {writerComparisons := compared} }
    else if !(peerCarried || ctx.peerWriter.any (matchesWriter a)) then
      { profileReject a.route .writer ev2 with
        probes := {writerComparisons := compared, peerComparisons := 1} }
    else
      let ev3 := { ev2 with writerChecked := true }
      if address % a.expected.alignment ≠ 0 then
        { profileReject a.route .storage ev3 with
           probes := {writerComparisons := compared, peerComparisons := 1} }
      else if decide (address = 0) || decide ((address + offset a h) % a.expected.alignment ≠ 0) ||
          decide (ctx.addressLimit ≤ address + offset a h) ||
          decide (ctx.addressLimit < address + extent a h) then
        { profileReject a.route .storage ev3 with
           probes := {writerComparisons := compared, peerComparisons := 1} }
      else
        let r := wireStage m a {control with bytes}
          { ev3 with addressChecked := true, alignmentChecked := true } a.route
        { r with probes := { r.probes with writerComparisons := compared, peerComparisons := 1 } }

/-- `admitCopy` over `judgeChecked`. -/
def admitCopyChecked (ctx : ProfileContext) (m : ProfileMode) (a : Agreement) (x : AdmittedExtent)
    (control : UPProtocol.Wires.Rpc.Packet) (image : Bytes) (dest : Nat) (writer : Option Writer)
    (copy : CopyObservation) (n : Nat) (carried peerCarried : Bool) : ProfileReport :=
  if !privateAccessOK a dest image n copy then
    profileReject a.route .storage { pathChecked := true, extentChecked := true }
  else gate a.route (judgeChecked ctx m a x control image dest writer carried peerCarried)

/-- The pre-copy refusal of a definite Value whose independent peer fingerprint is missing or
mismatched: one `.writer` refusal on acquired metadata, with no payload read, copy or view. -/
def peerRefusal (m : ProfileMode) (a : Agreement) : ProfileReport :=
  let ev : ValueEvidence := { accessChecked := true, pathChecked := true, extentChecked := true }
  { profileReject a.route .writer ev with
    probes :=
      { encodingComparisons := (admissionProbes m).encodingComparisons
        extentComparisons := 1, writerComparisons := 1, peerComparisons := 1 } }

/-- The pre-copy refusal of a copy-route frame whose setup-fixed destination overlaps a live
copy lease: one `.storage` refusal with no copy pass, no image and no view. -/
def destinationRefusal (m : ProfileMode) (a : Agreement) (x : AdmittedExtent) : ProfileReport :=
  { profileReject a.route .storage { pathChecked := true, extentChecked := true } with
    probes :=
      { encodingComparisons := (admissionProbes m).encodingComparisons
        extentComparisons := 1
        writerComparisons := if x = .value then 1 else 0
        peerComparisons := if x = .value then 1 else 0 } }

/-- Checked admission body: `admitFrame` with the definite-Value peer comparison and the copy
destination exclusion moved before the copy pass. A refusal at either reads, copies and exposes
no payload byte (zero copy passes, no private image). Otherwise the frame is judged with both
definite-Value comparisons carried, so each runs once. `live` is the ledger of live copy
destinations (empty when the caller holds no live lease). -/
def admitFrameChecked (ctx : ProfileContext) (m : ProfileMode) (a : Agreement) (f : Frame)
    (copy : CopyObservation := .stable) (live : DestinationLedger := []) : Transition :=
  match precheck ctx m a f with
  | .error rej => { report := rej }
  | .ok x =>
    let carried := x == .value
    if carried && !ctx.peerWriter.any (matchesWriter a) then { report := peerRefusal m a }
    else match a.path with
    | .direct _ =>
      let r := gate a.route
        (judgeChecked ctx m a x f.packet f.packet.bytes f.base f.writer carried carried)
      { report := { r with probes := mergeProbes m x false r.probes } }
    | .copy dest cap _ _ =>
      if !destinationFree live (dest, cap) then { report := destinationRefusal m a x }
      else
        let img : Image := ⟨{ f.packet with bytes := [] }, f.packet.bytes, dest,
          f.packet.bytes.length, x, f.writer, carried, f.base, f.generation, copy⟩
        let r := admitCopyChecked ctx m a x img.control img.image dest f.writer copy img.outer
          carried carried
        { report := { r with probes := mergeProbes m x true r.probes },
          trace := [img.image.length], image := some img }

/-- Admission body after the common gates, returning the report and the explicit trace of
shared-source copy passes of `admitFrame`. -/
def admitted (ctx : ProfileContext) (m : ProfileMode) (a : Agreement) (f : Frame)
    (copy : CopyObservation := .stable) : ProfileReport × List Nat :=
  let t := admitFrame ctx m a f copy
  (t.report, t.trace)

/-- Late refusal for a time verdict. A failed call-clock read ends the call but is not a
message refusal, so it carries no frame charge. -/
def lateReport (route : String) (v : UPProtocol.Wires.Rpc.Verdict) : ProfileReport :=
  if v = .clockFailed then { outcome := .error .clock } else profileReject route (lateRefusal v)

/-- Classify an accepted response from its verified row only. -/
def responseDecision (rep : ProfileReport) :
    Except UPProtocol.Wires.Rpc.Failure (UPProtocol.Wires.Rpc.Outcome Shape) :=
  match rep.outcome, rep.verified with
  | .error why, _ => .error (callCause why)
  | .ok shape, some p => .ok (UPProtocol.Wires.Rpc.outcome p shape none)
  | .ok _, none => .error (callCause .storage)

/-- The one profile native transition for every mode and both paths. Responses: a due call
(`callDue`: strictly after `D`, or a failed wall read) ends with expiry first and the frame is
the one execution debit `late`, with no membership check, no frame debit and no access to the
frame. Otherwise tie first, then membership, then the separately judged wall reading, response
age and operation bound (a delayed `Rpc.timeVerdict`, never evaluated for a nonmember), then
protection, then admission; the call is arbitrated with `arbitrateStep` from the verified row, so
frame-only expiry leaves it pending (`req~ssr-rpc-ttl-end-names-last-refusal~3`,
`req~ssr-clock-failure-no-frame-refusal~1`). -/
def transition (ctx : ProfileContext) (m : ProfileMode) (a : Agreement) (f : Frame)
    (now : Option Nat) (operation : Unit → Bool) (created ttl : Option Nat := none)
    (copy : CopyObservation := .stable) : Transition :=
  let protectedID := fun (_ : Unit) => encodingExit a f.packet == .matched
  match m with
  | .plain =>
    if operation () then admitFrame ctx m a f copy
    else { report := profileReject a.route .deadline }
  | .ingress t =>
    let q := UPProtocol.Wires.Rpc.screen t.table.plan f.packet.sender operation protectedID
      (fun _ => admitFrame ctx m a f copy)
    let r : Transition := match q with
      | .missing => { report := profileReject a.route .membership }
      | .expired => { report := profileReject a.route .deadline }
      | .unprotected => { report := profileReject a.route .unprotected }
      | .checked r => r
    { r with report := { r.report with gates := q.trace } }
  | .reply c tie =>
    if callDue c now then
      { report :=
          { outcome := .error .tie
            tieDebit := some .late
            client := some (UPProtocol.Wires.Rpc.step (α := Unit) c now .timer) } }
    else match decideTenure c tie with
    | .error why =>
      { report := { outcome := .error .tie, tieDebit := some why, client := some {call := c} } }
    | .ok token =>
      let v := fun (_ : Unit) =>
        profileTime c.deadline ⟨now, created, ttl, operation ()⟩
      let q := UPProtocol.Wires.Rpc.screen c.plan f.packet.sender (fun _ => v () == .onTime)
        protectedID (fun _ => admitFrame ctx m a f copy)
      let r : Transition := match q with
        | .missing => { report := profileReject a.route .membership }
        | .expired => { report := lateReport a.route (v ()) }
        | .unprotected => { report := profileReject a.route .unprotected }
        | .checked r => r
      let decision := responseDecision r.report
      { r with report := { r.report with
          gates := q.trace
          client := some (arbitrateStep c now (.arrival token decision))
          completion := decision.toOption } }

/-- The report and copy trace of the one `transition`. -/
def assessRoute (ctx : ProfileContext) (m : ProfileMode) (a : Agreement) (f : Frame)
    (now : Option Nat) (operation : Unit → Bool) (created ttl : Option Nat := none)
    (copy : CopyObservation := .stable) : ProfileReport × List Nat :=
  let t := transition ctx m a f now operation created ttl copy
  (t.report, t.trace)

/-- The checked profile native transition: `transition` with `admitFrameChecked` (definite-Value
peer ABI and copy-destination exclusion before the copy pass) and, on a response, the arrival
claim threaded through. The tie decided by `decideTenure` publishes the reservation
(`UPProtocol.Wires.Rpc.claimed`); membership, clocks, protection and admission run under that
held claim; and the due-first commit (`UPProtocol.Wires.Rpc.commitHeldDueFirst`) consumes the held
token on the claimed state, releasing the reservation on every exit. -/
def transitionChecked (ctx : ProfileContext) (m : ProfileMode) (a : Agreement) (f : Frame)
    (now : Option Nat) (operation : Unit → Bool) (created ttl : Option Nat := none)
    (copy : CopyObservation := .stable) (live : DestinationLedger := []) : Transition :=
  let protectedID := fun (_ : Unit) => encodingExit a f.packet == .matched
  match m with
  | .plain =>
    if operation () then admitFrameChecked ctx m a f copy live
    else { report := profileReject a.route .deadline }
  | .ingress t =>
    let q := UPProtocol.Wires.Rpc.screen t.table.plan f.packet.sender operation protectedID
      (fun _ => admitFrameChecked ctx m a f copy live)
    let r : Transition := match q with
      | .missing => { report := profileReject a.route .membership }
      | .expired => { report := profileReject a.route .deadline }
      | .unprotected => { report := profileReject a.route .unprotected }
      | .checked r => r
    { r with report := { r.report with gates := q.trace } }
  | .reply c tie =>
    if callDue c now then
      { report :=
          { outcome := .error .tie
            tieDebit := some .late
            client := some (UPProtocol.Wires.Rpc.step (α := Unit) c now .timer) } }
    else match decideTenure c tie with
    | .error why =>
      { report := { outcome := .error .tie, tieDebit := some why, client := some {call := c} } }
    | .ok token =>
      let held := UPProtocol.Wires.Rpc.claimed token
      let v := fun (_ : Unit) =>
        profileTime held.deadline ⟨now, created, ttl, operation ()⟩
      let q := UPProtocol.Wires.Rpc.screen held.plan f.packet.sender (fun _ => v () == .onTime)
        protectedID (fun _ => admitFrameChecked ctx m a f copy live)
      let r : Transition := match q with
        | .missing => { report := profileReject a.route .membership }
        | .expired => { report := lateReport a.route (v ()) }
        | .unprotected => { report := profileReject a.route .unprotected }
        | .checked r => r
      let decision := responseDecision r.report
      { r with report := { r.report with
          gates := q.trace
          client := some (UPProtocol.Wires.Rpc.commitHeldDueFirst held now
            (.arrival token.held decision))
          completion := decision.toOption } }

/-- The report and copy trace of the one `transitionChecked`. -/
def assessRouteChecked (ctx : ProfileContext) (m : ProfileMode) (a : Agreement) (f : Frame)
    (now : Option Nat) (operation : Unit → Bool) (created ttl : Option Nat := none)
    (copy : CopyObservation := .stable) (live : DestinationLedger := []) :
    ProfileReport × List Nat :=
  let t := transitionChecked ctx m a f now operation created ttl copy live
  (t.report, t.trace)

/-- Profile native assessment on either path (the report of `assessRoute`). -/
def assessProfile (ctx : ProfileContext) (m : ProfileMode) (a : Agreement) (f : Frame)
    (now : Option Nat) (operation : Unit → Bool) (created ttl : Option Nat := none)
    (copy : CopyObservation := .stable) : ProfileReport :=
  (assessRoute ctx m a f now operation created ttl copy).1

/-- Copy-route assessment with the explicit trace of shared-source copy passes. It is the same
transition as `assessProfile`. -/
def assessCopy (ctx : ProfileContext) (m : ProfileMode) (a : Agreement) (f : Frame)
    (now : Option Nat := none) (operation : Unit → Bool := fun _ => true)
    (created ttl : Option Nat := none) (copy : CopyObservation := .stable) :
    ProfileReport × List Nat :=
  assessRoute ctx m a f now operation created ttl copy

/-- Admission checks without the common gates, for direct inspection of a frame that already
passed them. -/
def inspectProfile (ctx : ProfileContext) (m : ProfileMode) (a : Agreement) (f : Frame) :
    ProfileReport :=
  (admitted ctx m a f).1

/-- Copy-route acquisition, indexed by the admitting profile context, mode (and so the tied
tenure or replay table) and agreement. It records the private image made by the one copy pass of
a `transition` (with the acquired control data, checked destination, carried extent and writer
evidence, and storage identity) together with that same transition's verdict. The private
constructor and the `admitted` evidence mean an image exists only when the full transition
passed every common gate and pre-acquisition check (definite-Value writer identity included) and
made its copy pass; the original shared packet is not retained. -/
structure Acquired (ctx : ProfileContext) (m : ProfileMode) (a : Agreement) where
  private mk ::
  /-- The private image record of the transition. -/
  data : Image
  /-- The verdict of the same transition. -/
  verdict : Except Refusal Shape
  /-- The full transition made exactly this copy pass and reached exactly this verdict. -/
  admitted : ∃ (f : Frame) (now : Option Nat) (operation : Unit → Bool)
      (created ttl : Option Nat),
    (transition ctx m a f now operation created ttl data.copy).image = some data ∧
    (transition ctx m a f now operation created ttl data.copy).report.outcome = verdict

namespace Acquired

variable {ctx : ProfileContext} {m : ProfileMode} {a : Agreement}

/-- Acquired control data and metadata. -/
def control (x : Acquired ctx m a) : UPProtocol.Wires.Rpc.Packet := x.data.control
/-- The private image. -/
def image (x : Acquired ctx m a) : Bytes := x.data.image
/-- The checked private destination. -/
def address (x : Acquired ctx m a) : Nat := x.data.address
/-- The admitted outer extent. -/
def outer (x : Acquired ctx m a) : Nat := x.data.outer
/-- The carried extent classification. -/
def extent (x : Acquired ctx m a) : AdmittedExtent := x.data.extent
/-- The writer evidence recorded at acquisition. -/
def writer (x : Acquired ctx m a) : Option Writer := x.data.writer
/-- Source allocation identity. -/
def base (x : Acquired ctx m a) : Nat := x.data.base
/-- Source storage tenure. -/
def generation (x : Acquired ctx m a) : Nat := x.data.generation
/-- Copy observation of the single pass. -/
def copy (x : Acquired ctx m a) : CopyObservation := x.data.copy

end Acquired

/-- Project an acquisition from one transition record `t` of the arrival, without evaluating the
transition again. -/
def acquireOf (ctx : ProfileContext) (m : ProfileMode) (a : Agreement) (f : Frame)
    (now : Option Nat)
    (operation : Unit → Bool) (created ttl : Option Nat) (copy : CopyObservation)
    (t : Transition) (ht : transition ctx m a f now operation created ttl copy = t) :
    Option (Acquired ctx m a) :=
  match hi : t.image with
  | none => none
  | some img =>
    if hc : img.copy = copy then
      some ⟨img, t.report.outcome,
        ⟨f, now, operation, created, ttl, hc ▸ ht ▸ hi, hc ▸ ht ▸ rfl⟩⟩
    else none

/-- Acquire only through the full transition: an image exists only after the tie, membership,
clocks, protection and pre-acquisition admission all passed for this context, mode and
agreement, so an inadmissible frame, a wrong tenure, a closed call or a definite Value with
refused writer identity is never copied. -/
def acquireCopy (ctx : ProfileContext) (m : ProfileMode) (a : Agreement) (f : Frame)
    (now : Option Nat := none) (operation : Unit → Bool := fun _ => true)
    (created ttl : Option Nat := none) (copy : CopyObservation := .stable) :
    Option (Acquired ctx m a) :=
  acquireOf ctx m a f now operation created ttl copy
    (transition ctx m a f now operation created ttl copy) rfl

/-- Storage identity of an acquired image in the lease store. -/
def Acquired.key {ctx : ProfileContext} {m : ProfileMode} {a : Agreement} (x : Acquired ctx m a) :
    Key :=
  ⟨x.base, x.generation, x.address⟩

/-- Diagnostic re-judgement of a private image on the image alone, under given writer
evidence: replacement writer evidence is refused as `.writer`. Views never use it; they carry
the verdict of the transition itself. -/
def inspectImage (ctx : ProfileContext) (m : ProfileMode) (a : Agreement) (x : Acquired ctx m a)
    (writer : Option Writer) : ProfileReport :=
  if writer ≠ x.writer then
    profileReject a.route .writer { accessChecked := true, pathChecked := true }
  else admitCopy ctx m a x.extent x.control x.image x.address x.writer x.copy x.outer
    x.data.writerChecked

/-- Check the entire lease binding on issuance and on every public read: live ownership, the
storage key, the acquisition path, the validated layout and header identity, and the stored
image compared by `sameReadable` (equal length, the exact wire header bytes and every readable
field span), never by raw padding bytes (`req~wire-native-padding-comparison-independent~1`,
`req~wire-native-padding-view-independent~1`). Header bytes stay compared exactly. -/
def installed {ctx : ProfileContext} {m : ProfileMode} {a : Agreement}
    (store : LeaseStore) (x : Acquired ctx m a) : Bool :=
  (store x.key).any fun l =>
    l.owner == .held && l.identity == x.key && l.path == a.path &&
    sameReadable m.core a l.bytes x.image &&
    l.layout == a.expected && l.headerLen == header m.core

/-- A validated private image: it exists only when the transition that acquired the image
accepted it as a Value. -/
structure ImageView (ctx : ProfileContext) (m : ProfileMode) (a : Agreement) where
  private mk ::
  /-- The acquired private image. -/
  acquired : Acquired ctx m a
  /-- Verified Value shape. -/
  shape : Shape
  /-- The acquiring transition accepted this shape. -/
  checked : acquired.verdict = .ok shape
  /-- Only Value shapes expose fields. -/
  value : shape.value = true

/-- Writer evidence used in validation: the one recorded at acquisition. -/
def ImageView.writer {ctx : ProfileContext} {m : ProfileMode} {a : Agreement}
    (v : ImageView ctx m a) :
    Option Writer :=
  v.acquired.writer

/-- Return an image capability only from the acquiring transition's accepted Value verdict,
under the recorded writer; other writer evidence yields no view. Nothing is judged again. -/
def validateImage (store : LeaseStore) (ctx : ProfileContext) (m : ProfileMode) (a : Agreement)
    (x : Acquired ctx m a)
    (writer : Option Writer) : Option (ImageView ctx m a) :=
  if writer ≠ x.writer ∨ installed store x = false then none
  else
    match h : x.verdict with
    | .error _ => none
    | .ok shape => if hv : shape.value = true then some ⟨x, shape, h, hv⟩ else none

private def extract (m : ProfileMode) (a : Agreement) (image : Bytes) (name : List String)
    (i : Nat) :
    Option Word := do
  let fields ← flatten [] 0 a.expected.size a.expected.layout
  let leaf ← fields.find? (fun y => decide (y.path = name))
  let n := width leaf.kind
  guard ((i + 1) * n ≤ leaf.range.size)
  let pos := offset a (header m.core) + leaf.range.offset + i * n
  guard (pos + n ≤ image.length)
  let bs := (image.drop pos).take n
  return ⟨leaf.kind, if a.expected.littleEndian then readLE bs else readBE bs⟩

/-- Typed read whose ownership is resolved through the current lease store at the image's own
storage identity, never supplied by the caller. -/
def readImageIn {ctx : ProfileContext} {m : ProfileMode} {a : Agreement} (store : LeaseStore)
    (v : ImageView ctx m a) (name : List String) (i : Nat) : Option Word := do
  guard (installed store v.acquired)
  extract m a v.acquired.image name i

/-- The full copy-route receive: the report of the one transition (with its single client or
replay update) together with a view projected from that same transition record's acquisition
and accepted Value verdict. -/
def receiveCopy (store : LeaseStore) (ctx : ProfileContext) (m : ProfileMode) (a : Agreement)
    (f : Frame)
    (now : Option Nat) (operation : Unit → Bool) (created ttl : Option Nat := none)
    (copy : CopyObservation := .stable) : ProfileReport × Option (ImageView ctx m a) :=
  let t := transition ctx m a f now operation created ttl copy
  (t.report, (acquireOf ctx m a f now operation created ttl copy t rfl).bind
    fun x => validateImage store ctx m a x x.writer)

/-- Publish a native Value view ONLY when the report is an accepted Value AND every check in
`ValueEvidence` passed. A Value with any check missing returns one `.nativeShape` charge and no
view; a still-open call has its claim released and the shape refusal recorded as its last
refusal, leaving any advisory to take precedence at expiry. An earlier refusal publishes
nothing and creates no new charge: its own optional charge and client update already travel in
the report (a failed clock read stays uncharged). -/
def publishProfileValue (route : String) (c : Option UPProtocol.Wires.Rpc.Client)
    (r : ProfileReport) :
    Except ChargeDetail (Option Shape) × Option UPProtocol.Wires.Rpc.Client :=
  match r.outcome with
  | .error _ => (.ok none, c)
  | .ok shape =>
    if shape.value then
      if r.evidence.complete then (.ok (some shape), c)
      else (.error ⟨route, .storage, .nativeShape, 1, .deferred⟩,
        c.map fun x => if x.openCall then
          { x with claimed := false, last := some (callCause .storage) } else x)
    else (.ok none, c)

/-- A binding identifies each frame by its allocation and storage generation. -/
abbrev FrameId := Nat × Nat

/-- Only the actual transition can authorize posting. Diagnostic details alone cannot. -/
structure ProfileCharge extends ChargeDetail where
  private mk ::
  /-- Allocation and generation of this arrival. -/
  frame : FrameId
  /-- Full governing plan, absent on an unprotected route. -/
  plan : Option Plan
  /-- Evidence of the originating refusal at this frame, route and plan. -/
  issued : ∃ ctx m a f now op created ttl copy,
    (transition ctx m a f now op created ttl copy).report.charge = some toChargeDetail ∧
    frame = (f.base, f.generation) ∧ plan = m.plan ∧ route = a.route

/-- Project a postable charge from a single transition without running admission again. -/
def transitionCharge (ctx : ProfileContext) (m : ProfileMode) (a : Agreement) (f : Frame)
    (now : Option Nat) (op : Unit → Bool) (created ttl : Option Nat) (copy : CopyObservation)
    (t : Transition) (same : transition ctx m a f now op created ttl copy = t) :
    Option ProfileCharge :=
  match h : t.report.charge with
  | none => none
  | some d =>
    if hr : d.route = a.route then
      some ⟨d, (f.base, f.generation), m.plan,
        ⟨ctx, m, a, f, now, op, created, ttl, copy, same ▸ h, rfl, rfl, hr⟩⟩
    else none

/-- One posted profile debit: the refused frame identity, the tied plan and the profile charge
with its authoritative bin. -/
structure PostedCharge where
  /-- Refused frame identity. -/
  frame : FrameId
  /-- Tied receiving plan. -/
  plan : Option Plan
  /-- Posted profile charge. -/
  charge : ProfileCharge

/-- Reachable custody and single-use frame-debit history for profile native frames. -/
structure ProfileCustodyHistory where
  /-- Linear lease store with revocation tombstones. -/
  leases : LeaseStore := fun _ => none
  /-- Posted profile debits, newest first. -/
  posted : List PostedCharge := []
  /-- Writable destinations of every live (held or deferred) copy lease. -/
  liveDest : DestinationLedger := []

/-- Whether a frame identity has already been debited. -/
def ProfileCustodyHistory.charged (h : ProfileCustodyHistory) (frameId : FrameId) : Bool :=
  h.posted.any (fun e => e.frame == frameId)

/-- Count of posted debits in one profile bin of one plan and route. -/
def ProfileCustodyHistory.count (h : ProfileCustodyHistory) (p : Option Plan) (route : String)
    (bin : ProfileCounter) : Nat :=
  (h.posted.filter fun e => decide (e.plan = p) && e.charge.route == route &&
    e.charge.counter == bin).length

/-- Post one profile charge for a refused frame identity into the tied plan and route, at most
once. The authoritative profile bin is posted as carried; a charge naming another route, a bin
other than its cause's profile bin, or a count other than one changes nothing. -/
def ProfileCustodyHistory.post (h : ProfileCustodyHistory) (frameId : FrameId) (p : Option Plan)
    (route : String) (c : ProfileCharge) : ProfileCustodyHistory :=
  if h.charged frameId || c.frame != frameId || c.plan != p ||
      c.route != route || c.count != 1 ||
      c.counter != profileCounterFor c.cause then h
  else { h with posted := ⟨frameId, p, c⟩ :: h.posted }

/-- Legal custody steps of the profile history. -/
inductive CustodyStep : ProfileCustodyHistory → ProfileCustodyHistory → Prop where
  /-- Install a newly borrowed lease. A copy lease is installed only when its writable
  destination overlaps no live copy lease, so two live leases never alias one destination
  (`req~sdk-owned-frame-held-not-reused~3`); its destination is then recorded as live. -/
  | install (h : ProfileCustodyHistory) (l : Lease)
      (free : admitsDestination h.liveDest l = true) :
      CustodyStep h
        { h with
          leases := installLease h.leases l
          liveDest := addLive h.leases h.liveDest l }
  /-- Release a lease by key. An immediate completion returns the lease and frees its
  destination; a deferred return keeps the destination reserved. -/
  | release (h : ProfileCustodyHistory) (k : Key) (immediate : Bool) :
      CustodyStep h
        { h with
          leases := releaseInStore h.leases k immediate
          liveDest := dropLive h.liveDest k immediate }
  /-- Post one profile charge. -/
  | charge (h : ProfileCustodyHistory) (frameId : FrameId) (p : Option Plan) (route : String)
      (c : ProfileCharge) : CustodyStep h (h.post frameId p route c)

/-- Reachability under legal custody steps. -/
inductive CustodyReachable : ProfileCustodyHistory → ProfileCustodyHistory → Prop where
  /-- No step. -/
  | refl (h : ProfileCustodyHistory) : CustodyReachable h h
  /-- One more legal step. -/
  | step {h i j : ProfileCustodyHistory} :
      CustodyReachable h i → CustodyStep i j → CustodyReachable h j

/-! ### Checked end-to-end acquisition, view and custody

`transitionChecked` judges the definite-Value peer ABI and the copy-destination exclusion before
the copy pass, but only `assessRouteChecked` used it. The entry points below carry the live
destination ledger of the custody history into the acquisition, so no copy pass, image,
installation or view of a copy-route frame happens while its setup-fixed destination overlaps a
held or deferred copy lease, or when the peer ABI of a definite Value (`precheck … = .ok .value`)
is refused. An equal-extent response (`P = E = H = 48`) that reaches selection on a copy route is
outside that premise: it stages its `H`-byte private header in one pass before judgement refuses
the peer, and still exposes no installation or view. The governed `acquireCopy` and
`receiveCopy` stay as compatibility projections; whenever the checked transition admits, it is
exactly the governed one (`transitionChecked_eq_transition`). -/

/-- Checked copy-route acquisition against the live destination ledger `live`: an image exists
only when the checked transition made the copy pass. The acquisition is then the governed
projection of that same, identical transition record. -/
def acquireCopyChecked (live : DestinationLedger) (ctx : ProfileContext) (m : ProfileMode)
    (a : Agreement) (f : Frame) (now : Option Nat := none)
    (operation : Unit → Bool := fun _ => true) (created ttl : Option Nat := none)
    (copy : CopyObservation := .stable) : Option (Acquired ctx m a) :=
  match (transitionChecked ctx m a f now operation created ttl copy live).image with
  | none => none
  | some _ => acquireCopy ctx m a f now operation created ttl copy

/-- Install the binding's lease of an acquisition by the exclusive custody step: the lease must
be the acquisition's storage identity and its writable destination must be free of every live
copy destination (`CustodyStep.install`). -/
def installAcquired (hist : ProfileCustodyHistory) {ctx : ProfileContext} {m : ProfileMode}
    {a : Agreement} (x : Acquired ctx m a) (l : Lease) : Option ProfileCustodyHistory :=
  if l.identity = x.key ∧ admitsDestination hist.liveDest l = true ∧
      (hist.leases l.identity).isNone then
    some { hist with leases := installLease hist.leases l
                     liveDest := addLive hist.leases hist.liveDest l }
  else none

/-- The checked end-to-end copy-route receive, tied to the custody history: the checked
transition runs against the history's live destination ledger before any copy pass; an
acquisition's lease is installed by the exclusive custody step; the view is validated on the
installed store. Returns the checked report, its copy trace and, when every step passed, the
next custody history with the view. -/
def receiveCopyChecked (hist : ProfileCustodyHistory) (l : Lease) (ctx : ProfileContext)
    (m : ProfileMode) (a : Agreement) (f : Frame) (now : Option Nat) (operation : Unit → Bool)
    (created ttl : Option Nat := none) (copy : CopyObservation := .stable) :
    ProfileReport × List Nat × Option (ProfileCustodyHistory × ImageView ctx m a) :=
  let t := transitionChecked ctx m a f now operation created ttl copy hist.liveDest
  (t.report, t.trace,
    (acquireCopyChecked hist.liveDest ctx m a f now operation created ttl copy).bind fun x =>
      (installAcquired hist x l).bind fun next =>
        (validateImage next.leases ctx m a x x.writer).map fun v => (next, v))

/-- The held copy lease of a checked acquisition, gated on that acquisition's own accepted Value
verdict and issued from its own private image, acquired control data and recorded writer under its
own storage identity through the neutral Value judgement (`issueJudged`): no second source read,
no second copy pass and no pre-borrowed lease. An acquisition whose verdict is a refusal (for
example a post-copy check-1 or judgement refusal that still holds its image) or a non-Value shape
issues no lease. -/
def acquiredLease {ctx : ProfileContext} {m : ProfileMode} {a : Agreement}
    (x : Acquired ctx m a) : Option Lease :=
  match x.verdict with
  | .ok shape =>
    if shape.value then issueJudged m.core a x.key x.control x.writer x.image else none
  | .error _ => none

/-- The checked end-to-end copy-route receive including lease issuance, starting from no
pre-borrowed lease. The checked transition runs against the history's live destination ledger
before any copy pass, and against the peer ABI before the copy of a definite Value
(`precheck … = .ok .value`); an equal-extent response (`P = E = H = 48`) first stages its
`H`-byte private header, so its peer refusal comes after that one header pass. Only an
acquisition of that transition's own image with an accepted Value verdict issues its held lease
(`acquiredLease`), which is installed by the exclusive custody step and validated on the
installed store. The returned trace is the checked transition's own trace and nothing else
copies: one pass on a copy-route frame that passed the pre-copy checks, none on a pre-copy
refusal. -/
def receiveCopyIssued (hist : ProfileCustodyHistory) (ctx : ProfileContext) (m : ProfileMode)
    (a : Agreement) (f : Frame) (now : Option Nat) (operation : Unit → Bool)
    (created ttl : Option Nat := none) (copy : CopyObservation := .stable) :
    ProfileReport × List Nat × Option (ProfileCustodyHistory × ImageView ctx m a) :=
  let t := transitionChecked ctx m a f now operation created ttl copy hist.liveDest
  (t.report, t.trace,
    (acquireCopyChecked hist.liveDest ctx m a f now operation created ttl copy).bind fun x =>
      (acquiredLease x).bind fun l =>
        (installAcquired hist x l).bind fun next =>
          (validateImage next.leases ctx m a x x.writer).map fun v => (next, v))

/-- Obtain shared control and metadata within the enclosing extent before any projection.
For already-private records the binding supplies a Frame with `.owned` directly. -/
def acquireShared (enclosing : Nat) (control metadata : Span) (reserved raceSafe : Bool)
    (project : (src : MetadataSource) → {f : Frame // f.records = src}) : Option Frame := do
  let src ← acquireRecords enclosing control metadata reserved raceSafe
  return (project src).val

/-- All inputs to a single checked arrival, including the pre-copy live lease table. -/
structure Arrival where
  /-- Immutable pre-state for this observation. -/
  before : ProfileCustodyHistory
  /-- Independently provisioned peer. -/
  ctx : ProfileContext
  /-- Includes the receiving plan. -/
  mode : ProfileMode
  /-- Exact route contract. -/
  agreement : Agreement
  /-- Complete physical identity and bytes. -/
  frame : Frame
  /-- Fallible arrival clock. -/
  now : Option Nat
  /-- Observed operation authorization. -/
  operation : Bool
  /-- UUID creation time when present. -/
  created : Option Nat
  /-- Positive time limit when present. -/
  ttl : Option Nat
  /-- Observation from the single private copy. -/
  copy : CopyObservation
  /-- Route-local receive ordinal, fresh per arrival and stable across reports of that arrival.
  Used only when a refused null base supplies no physical identity. -/
  arrivalId : Nat

/-- Exactly one route transition supplies the report and any debit. -/
def Arrival.run (x : Arrival) : Transition :=
  transitionChecked x.ctx x.mode x.agreement x.frame x.now (fun _ => x.operation)
    x.created x.ttl x.copy x.before.liveDest

/-- The index is the full invocation, never just an allocation address. -/
structure CheckedCharge (x : Arrival) where
  private mk ::
  /-- Diagnostic projected from the checked refusal. -/
  detail : ChargeDetail
  /-- Exact checked origin including live destinations and generation. -/
  issued : x.run.report.charge = some detail

/-- Posting is possible only on the originating transition. -/
def chargeChecked (x : Arrival) : Option (CheckedCharge x) :=
  match h : x.run.report.charge with
  | none => none
  | some d => if d.route = x.agreement.route ∧ d.count = 1 ∧
      d.counter = profileCounterFor d.cause then some ⟨d, h⟩ else none

/-- Retain the invocation with its debit, making an unrelated frame unrepresentable. -/
abbrev DebitHistory := List ((x : Arrival) × CheckedCharge x)

/-- Scope physical identities by route. For null addresses, distinguish new refusals
by receive ordinal while retaining idempotence for repeated reports. -/
def postChecked (xs : DebitHistory) (x : Arrival) (debit : CheckedCharge x) : DebitHistory :=
  if xs.any (fun y => y.1.agreement.route == x.agreement.route &&
      y.1.frame.base == x.frame.base && y.1.frame.generation == x.frame.generation &&
      (x.frame.base != 0 || y.1.arrivalId == x.arrivalId)) then xs
  else ⟨x, debit⟩ :: xs

end UPProtocol.Profile.Wires.Native
