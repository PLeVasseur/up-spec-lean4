import UPProtocol.Spec.Profile.Wires.Rpc
import UPProtocol.Spec.Wires.Lease
import UPProtocol.Spec.Wires.Native

/-!
# Profile native integrity setup, one ordered admission transition, value evidence and custody

Owns the Rust-profile native protection composition refinements above neutral
`UPProtocol.Spec.Wires.Native` and `UPProtocol.Spec.Wires.Lease`. One transition,
`assessRoute`, serves both access paths, so a lemma about the direct path and one about the copy
path describe the same verdicts:

1. Tie, raw membership, the separately judged clocks and protection (`Rpc.timeVerdict`,
   ).
2. Pre-acquisition admission on control data and metadata only (`precheck`): profile setup with
   its exact cause, encoding, legal non-null representable storage (
   ) and the admitted extent. A refusal here reads no payload byte.
3. Direct route: judge the shared bytes in place. Copy route: one bounded copy pass into the
   checked private destination, then judge the private image only.
4. `judge`: branch selection, writer before value alignment, checked inner address, then the
   neutral wire check whose replay receipt is preserved on every judged or contended outcome

5. The Value evidence gate runs before acceptance, so an incomplete Value is refused, charged
   once and recorded on the call instead of completing it.

Raw image extraction is private: a typed read requires an `ImageView`, which exists only after
successful Value validation. Custody history posts profile charges through one
single-use transition.

## Main definitions

`NativeProfileRecord`, `PortPolicy`, `ProfileContext`, `IntegritySetupCause`,
`ProfileSetupIssue`, `setupNativeProfile`, `ProfileCounter`, `ProfileCharge`, `ValueEvidence`,
`ProfileReport`, `precheck`, `judge`, `assessRoute`, `assessProfile`, `assessCopy`,
`acquireCopy`, `ImageView`, `validateImage`, `readImage`, `publishProfileValue`,
`ProfileCustodyHistory`.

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
* `safety/requirements/up-rust/up-l1/integrity/copy-route-setup-and-heap.adoc`
  * `req~ssr-integrity-zero-copy-demand-refused~1`
  * `req~ssr-integrity-shared-state-default~2`, `req~ssr-integrity-two-way-port-refused~1`
* `safety/requirements/up-rust/up-l1/integrity/copy-route-acquisition.adoc`
  * `req~ssr-integrity-copy-acquire~2`, `req~ssr-integrity-copy-place-from-acquired~1`
  * `req~ssr-integrity-copy-after-admission~1`
* `safety/requirements/up-rust/up-l1/wires/native.adoc`
  * `req~ssr-native-zero-size-domain-only~1`, `req~ssr-native-union-domain-only~1`
* `safety/requirements/up-rust/up-l1/wires/e2e-native-profile-v1.adoc`
  * `req~ssr-e2e-native-identifier-stated~1`, `req~ssr-e2e-native-identifier-equality~1`
  * `req~ssr-e2e-native-identifier-refused~1`
* `up-l1/wires/native/in-place-and-bounds.adoc`
  * `req~wire-native-copy-route-control-acquired~2`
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

/-- The built-in private-use identifier of the native composition. -/
def builtinIdentifier : Nat := 0xF0E2

/-- The Rust profile record a protected native route states at setup. -/
structure NativeProfileRecord where
  /-- Stated profile name. -/
  profile : String
  /-- Stated payload encoding identifier. -/
  identifier : Nat
  /-- A deployment-agreed alternative identifier, if any. -/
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

/-- Port integrity policy of the route, independent of the selected path. -/
structure PortPolicy where
  /-- Receiving port integrity level. -/
  readerLevel : Nat
  /-- Writer level, or `none` when unknown. -/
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
  deriving DecidableEq, Repr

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
  /-- The stated identifier is neither built in nor agreed. -/
  | identifierUnagreed (stated : Nat)
  /-- The stated identifier differs from the native agreement's. -/
  | identifierMismatch (stated agreed : Nat)
  /-- A reader demanding zero-copy on a crossing or unknown-level route. -/
  | zeroCopyDemandRefused (readerLevel : Nat) (writerLevel : Option Nat)
  /-- On two-way shared state, a port level differs from the service level. -/
  | twoWayPortLevel (readerLevel : Nat) (writerLevel : Option Nat) (serviceLevel : Nat)
  /-- Direct sharing requires a known writer integrity level. -/
  | unknownDirectWriter (readerLevel : Nat)
  /-- Known direct writer level is strictly below reader level. -/
  | insufficientDirectWriter (readerLevel writerLevel : Nat)
  /-- Bilateral direct service requires writer, reader and service levels to agree. -/
  | bilateralLevelMismatch (readerLevel writerLevel serviceLevel : Nat)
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

/-- Profile checks beyond the neutral base, in order: the Rust-only domain for zero-size and
union types, the stated profile record of a protected route (name, private-use range, built-in
or agreed identifier, equality with the native agreement) and the port policy (zero-copy demand
on a crossing route, two-way level equality). -/
def recordChecks (ctx : ProfileContext) (a : Agreement) (h : Nat) :
    Option IntegritySetupCause :=
  let zero := decide (a.expected.size = 0)
  let union := hasUnion a.expected.layout
  let crossing := ctx.ports.writerLevel.all (fun w => w < ctx.ports.readerLevel)
  let twoWay := ctx.ports.direction != some .oneWay
  if (zero || union) && ctx.domain != .rustOnly then some (.domainExcluded zero union)
  else if h ≠ 0 && ctx.record.profile != profileName then
    some (.profileName ctx.record.profile)
  else if h ≠ 0 && !decide (0xf000 ≤ ctx.record.identifier ∧ ctx.record.identifier ≤ 0xfffe)
    then some (.identifierRange ctx.record.identifier)
  else if h ≠ 0 && ctx.record.identifier != builtinIdentifier &&
      ctx.record.agreed != some ctx.record.identifier then
    some (.identifierUnagreed ctx.record.identifier)
  else if h ≠ 0 && ctx.record.identifier != a.encoding then
    some (.identifierMismatch ctx.record.identifier a.encoding)
  else if ctx.ports.demandsZeroCopy && crossing then
    some (.zeroCopyDemandRefused ctx.ports.readerLevel ctx.ports.writerLevel)
  else if twoWay && (ctx.ports.readerLevel != ctx.ports.serviceLevel ||
      ctx.ports.writerLevel != some ctx.ports.serviceLevel) then
    some (.twoWayPortLevel ctx.ports.readerLevel ctx.ports.writerLevel ctx.ports.serviceLevel)
  else none

/-- Path eligibility: direct trust and bilateral levels, or a reserved, stable, non-null,
representable, aligned and large enough private copy destination. -/
def pathChecks (ctx : ProfileContext) (a : Agreement) (h : Nat) :
    Option IntegritySetupCause :=
  match a.path with
  | .direct t =>
    match t.writerLevel with
    | none => some (.unknownDirectWriter t.readerLevel)
    | some w =>
      if w < t.readerLevel then some (.insufficientDirectWriter t.readerLevel w)
      else if t.bilateral && (w ≠ t.readerLevel || t.readerLevel ≠ t.serviceLevel) then
        some (.bilateralLevelMismatch t.readerLevel w t.serviceLevel)
      else none
  | .copy dest cap reserved stable =>
    if !reserved then some .copyUnreserved
    else if !stable then some .copyMechanismUnstable
    else if dest = 0 then some .copyNullDestination
    else if dest + cap > ctx.addressLimit then some (.addressRange ctx.addressLimit)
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
  | some iss => some (bad (.core iss))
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
  | .profileName _ | .identifierRange _ | .identifierUnagreed _ | .identifierMismatch _ _ =>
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
  /-- Other setup, metadata or deadline refusal. -/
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
structure ProfileCharge where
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

/-- Legal stable byte access on control data only. The source allocation is non-null and fits
the platform address space; on `.copy` paths the private destination is non-null, aligned,
representable, large enough and disjoint. -/
def legalAccessOK (ctx : ProfileContext) (a : Agreement) (f : Frame) : Bool :=
  let n := f.packet.bytes.length
  let baseOK := f.packet.present && f.exclusive &&
    decide (f.base ≠ 0 ∧ f.base + f.capacity ≤ ctx.addressLimit ∧ n ≤ f.capacity ∧
      n ≤ f.initialized)
  match a.path with
  | .direct _ => baseOK
  | .copy addr cap reserved stable =>
    baseOK && reserved && stable &&
      decide (addr ≠ 0 ∧ addr + cap ≤ ctx.addressLimit ∧ addr ≠ f.base ∧
        addr % a.expected.alignment = 0 ∧
        n ≤ cap ∧ (addr + cap ≤ f.base ∨ f.base + f.capacity ≤ addr))

/-- Full profile native report carrying verified shape, explicit `ValueEvidence`, unified
`ProfileCharge`, any exact setup cause, the preserved replay receipt and the arbitrated client
update. -/
structure ProfileReport where
  /-- Exact failure or verified shape. -/
  outcome : Except Refusal Shape
  /-- Per-check value evidence collected along the admission path. -/
  evidence : ValueEvidence := {}
  /-- Unified profile charge (including for plain native routes). -/
  charge : Option ProfileCharge := none
  /-- Exact profile setup cause behind a setup refusal. -/
  setupIssue : Option ProfileSetupIssue := none
  /-- Replay receipt on protected ingress, preserved on every judged or contended outcome
-/
  update : Option Replay.Receipt := none
  /-- Arbitrated client state on protected responses. -/
  client : Option UPProtocol.Wires.Rpc.Update := none
  /-- Accepted RPC outcome. -/
  completion : Option (UPProtocol.Wires.Rpc.Outcome Shape) := none

/-- Construct a profile rejection carrying its unified `ProfileCharge`. -/
def profileReject (route : String) (why : Refusal) (ev : ValueEvidence := {}) :
    ProfileReport :=
  { outcome := .error why
    evidence := ev
    charge := some ⟨route, why, profileCounterFor why, 1, .deferred⟩ }

/-- The payload extent admitted for this mode, decided from the length alone, before any
payload byte is read. -/
def admittedLength (m : Mode) (a : Agreement) (n : Nat) : Bool :=
  match m with
  | .reply _ _ => n == 48 || n == extent a 48
  | _ => n == extent a (header m)

/-- Pre-acquisition admission on control data and metadata only: profile setup (with its exact
cause), encoding, legal non-null representable access, and the admitted extent. A refusal here
reads no payload byte. -/
def precheck (ctx : ProfileContext) (m : Mode) (a : Agreement) (f : Frame) :
    Option ProfileReport :=
  match setupNativeProfile ctx a (header m) with
  | some iss => some {profileReject a.route (setupRefusal iss) with setupIssue := some iss}
  | none =>
    if f.packet.encoding != a.encoding then some (profileReject a.route .encoding)
    else if !legalAccessOK ctx a f then some (profileReject a.route .storage)
    else if !admittedLength m a f.packet.bytes.length then
      some (profileReject a.route .length {accessChecked := true, pathChecked := true})
    else none

/-- The wire stage on the judged bytes: the neutral protected ingress (whose receipt is kept on
every judged or contended refusal) or the independent reply wire check. -/
def wireStage (m : Mode) (a : Agreement) (pkt : UPProtocol.Wires.Rpc.Packet)
    (ev : ValueEvidence) (route : String) : ProfileReport :=
  match m with
  | .plain => { outcome := .ok .plainValue, evidence := ev }
  | .ingress t =>
    let r := Native.ingress t a pkt
    match r.outcome with
    | .error why => { profileReject route why ev with update := r.update }
    | .ok shape => { outcome := .ok shape, evidence := ev, update := r.update }
  | .reply c _ =>
    let r := Native.verifyReplyWire c a pkt
    match r.outcome with
    | .error why => profileReject route why ev
    | .ok shape => { outcome := .ok shape, evidence := ev }

/-- Judge admitted bytes at a storage address, after admission: non-null address, branch,
writer FIRST, then alignment and the checked inner address on the Value branch only, then the
wire stage. It reads only the given bytes, never the shared source. -/
def judge (ctx : ProfileContext) (m : Mode) (a : Agreement)
    (control : UPProtocol.Wires.Rpc.Packet) (bytes : Bytes) (address : Nat)
    (writer : Option Writer) : ProfileReport :=
  let h := header m
  let ev0 : ValueEvidence := { accessChecked := true, pathChecked := true }
  if address = 0 then profileReject a.route .storage ev0
  else
    let ev1 := { ev0 with addressChecked := true }
    match select m a bytes with
    | none => profileReject a.route .length ev1
    | some br =>
      let ev2 := { ev1 with extentChecked := true }
      if br = .value then
        if !writer.any (matchesWriter a) then profileReject a.route .writer ev2
        else
          let ev3 := { ev2 with writerChecked := true }
          if address % a.expected.alignment ≠ 0 ||
              (address + offset a h) % a.expected.alignment ≠ 0 ||
              decide (ctx.addressLimit < address + extent a h) then
            profileReject a.route .storage { ev3 with addressChecked := false }
          else wireStage m a {control with bytes} { ev3 with alignmentChecked := true } a.route
      else wireStage m a {control with bytes} ev2 a.route

/-- The Value evidence gate before acceptance: a Value shape with any missing check becomes one
`.storage` (`.nativeShape`) refusal, keeping its replay receipt. -/
def gate (route : String) (r : ProfileReport) : ProfileReport :=
  match r.outcome with
  | .ok shape =>
    if shape.value && !r.evidence.complete then
      { profileReject route .storage r.evidence with update := r.update }
    else r
  | .error _ => r

/-- Copy-route acquisition: the acquired control data and metadata, the private payload image
made by exactly one copy pass, and the checked destination. The private constructor means an
image exists only through `acquireCopy`. -/
structure Acquired where
  private mk ::
  /-- Control data and metadata as acquired; its byte field is unused. -/
  control : UPProtocol.Wires.Rpc.Packet
  /-- Immutable private image of the payload, made once. -/
  image : Bytes
  /-- Checked, setup-reserved private destination address. -/
  address : Nat
  deriving DecidableEq, Repr

/-- Acquire only after pre-acquisition admission succeeded on control data: an inadmissible
frame is never copied. -/
def acquireCopy (ctx : ProfileContext) (m : Mode) (a : Agreement) (f : Frame) :
    Option Acquired :=
  match a.path with
  | .direct _ => none
  | .copy dest _ _ _ =>
    if (precheck ctx m a f).isNone then
      some ⟨{ f.packet with bytes := [] }, f.packet.bytes.map id, dest⟩
    else none

/-- Judge a private image, all on the image alone. -/
def inspectImage (ctx : ProfileContext) (m : Mode) (a : Agreement) (x : Acquired)
    (writer : Option Writer) : ProfileReport :=
  gate a.route (judge ctx m a x.control x.image x.address writer)

/-- Admission body after the common gates, returning the report and the explicit trace of
shared-source copy passes (each entry is the number of payload bytes read by one pass). The
direct route reads in place and makes no copy; the copy route makes one bounded pass after
admission. -/
def admitted (ctx : ProfileContext) (m : Mode) (a : Agreement) (f : Frame) :
    ProfileReport × List Nat :=
  match precheck ctx m a f with
  | some rej => (rej, [])
  | none =>
    match a.path with
    | .direct _ => (gate a.route (judge ctx m a f.packet f.packet.bytes f.base f.writer), [])
    | .copy dest _ _ _ =>
      let image := f.packet.bytes.map id
      (gate a.route (judge ctx m a { f.packet with bytes := [] } image dest f.writer),
        [image.length])

/-- Late refusal for a time verdict. A failed call-clock read ends the call but is not a
message refusal, so it carries no frame charge. -/
def lateReport (route : String) (v : UPProtocol.Wires.Rpc.Verdict) : ProfileReport :=
  if v = .clockFailed then { outcome := .error .clock } else profileReject route (lateRefusal v)

/-- The one profile native transition for every mode and both paths (
). Responses: tie first, then membership, then the separately judged
wall reading, call deadline, response age and operation bound (`Rpc.timeVerdict`), then
protection, then admission; the call is arbitrated with `arbitrateStep`, so frame-only expiry
leaves it pending and only call expiry or a failed clock read ends it. -/
def assessRoute (ctx : ProfileContext) (m : Mode) (a : Agreement) (f : Frame)
    (now : Option Nat) (operation : Unit → Bool) (created ttl : Option Nat := none) :
    ProfileReport × List Nat :=
  let protectedID := fun (_ : Unit) => f.packet.present && f.packet.encoding == a.encoding
  match m with
  | .plain =>
    if operation () then admitted ctx m a f else (profileReject a.route .deadline, [])
  | .ingress t =>
    match UPProtocol.Wires.Rpc.screen t.plan f.packet.sender operation protectedID
        (fun _ => admitted ctx m a f) with
    | .missing => (profileReject a.route .membership, [])
    | .expired => (profileReject a.route .deadline, [])
    | .unprotected => (profileReject a.route .unprotected, [])
    | .checked r => r
  | .reply c tie =>
    match UPProtocol.Wires.Rpc.correlate c tie with
    | none => ({ profileReject a.route .tie with client := some { call := c } }, [])
    | some token =>
      let v := UPProtocol.Wires.Rpc.timeVerdict c.deadline ⟨now, created, ttl, operation ()⟩
      let q := UPProtocol.Wires.Rpc.screen c.plan f.packet.sender (fun _ => v == .onTime)
        protectedID (fun _ => admitted ctx m a f)
      let (rep, reads) := match q with
        | .missing => (profileReject a.route .membership, [])
        | .expired => (lateReport a.route v, [])
        | .unprotected => (profileReject a.route .unprotected, [])
        | .checked r => r
      let decision :
          Except UPProtocol.Wires.Rpc.Failure (UPProtocol.Wires.Rpc.Outcome Shape) :=
        match rep.outcome with
        | .error why => .error (callCause why)
        | .ok shape => .ok (UPProtocol.Wires.Rpc.outcome f.packet shape none)
      ({ rep with
        client := some (arbitrateStep c now (.arrival token decision))
        completion := decision.toOption }, reads)

/-- Profile native assessment on either path (the report of `assessRoute`). -/
def assessProfile (ctx : ProfileContext) (m : Mode) (a : Agreement) (f : Frame)
    (now : Option Nat) (operation : Unit → Bool) (created ttl : Option Nat := none) :
    ProfileReport :=
  (assessRoute ctx m a f now operation created ttl).1

/-- Copy-route assessment with the explicit trace of shared-source copy passes. It is the same
transition as `assessProfile`. -/
def assessCopy (ctx : ProfileContext) (m : Mode) (a : Agreement) (f : Frame)
    (now : Option Nat := none) (operation : Unit → Bool := fun _ => true)
    (created ttl : Option Nat := none) : ProfileReport × List Nat :=
  assessRoute ctx m a f now operation created ttl

/-- Admission checks without the common gates, for direct inspection of a frame. -/
def inspectProfile (ctx : ProfileContext) (m : Mode) (a : Agreement) (f : Frame) :
    ProfileReport :=
  (admitted ctx m a f).1

/-- A validated private image: it exists only when the image passed every Value check
-/
structure ImageView (ctx : ProfileContext) (m : Mode) (a : Agreement) where
  private mk ::
  /-- The acquired private image. -/
  acquired : Acquired
  /-- Writer evidence used in validation. -/
  writer : Option Writer
  /-- Verified Value shape. -/
  shape : Shape
  /-- The image validated to this shape. -/
  checked : (inspectImage ctx m a acquired writer).outcome = .ok shape
  /-- Only Value shapes expose fields. -/
  value : shape.value = true

/-- Return an image capability only after successful Value validation. -/
def validateImage (ctx : ProfileContext) (m : Mode) (a : Agreement) (x : Acquired)
    (writer : Option Writer) : Option (ImageView ctx m a) :=
  match h : (inspectImage ctx m a x writer).outcome with
  | .error _ => none
  | .ok shape => if hv : shape.value = true then some ⟨x, writer, shape, h, hv⟩ else none

private def extract (m : Mode) (a : Agreement) (image : Bytes) (name : List String) (i : Nat) :
    Option Word := do
  let fields ← flatten [] 0 a.expected.size a.expected.layout
  let leaf ← fields.find? (fun y => decide (y.path = name))
  let n := width leaf.kind
  guard ((i + 1) * n ≤ leaf.range.size)
  let pos := offset a (header m) + leaf.range.offset + i * n
  guard (pos + n ≤ image.length)
  let bs := (image.drop pos).take n
  return ⟨leaf.kind, if a.expected.littleEndian then readLE bs else readBE bs⟩

/-- Typed read of one element from a validated private image, checking on every read that the
private image is still held by its current owner. -/
def readImage {ctx : ProfileContext} {m : Mode} {a : Agreement} (v : ImageView ctx m a)
    (owner : UPProtocol.Wires.Rpc.Owner) (name : List String) (i : Nat) : Option Word := do
  guard (owner = .held)
  extract m a v.acquired.image name i

/-- Publish a native Value view ONLY when the verified shape is a Value AND every check in
`ValueEvidence` passed. A Value with any check missing returns one `.nativeShape` charge and no
view; a still-open call has its claim released and the shape refusal recorded as its last
refusal, leaving any advisory to take precedence at expiry. -/
def publishProfileValue (route : String) (c : Option UPProtocol.Wires.Rpc.Client)
    (r : ProfileReport) :
    Except ProfileCharge (Option Shape) × Option UPProtocol.Wires.Rpc.Client :=
  match r.outcome with
  | .error why =>
    (.error ⟨route, why, profileCounterFor why, 1, .deferred⟩, c)
  | .ok shape =>
    if shape.value then
      if r.evidence.complete then (.ok (some shape), c)
      else (.error ⟨route, .storage, .nativeShape, 1, .deferred⟩,
        c.map fun x => if x.openCall then
          { x with claimed := false, last := some (callCause .storage) } else x)
    else (.ok none, c)

/-- Reachable custody and single-use frame-debit history for profile native frames
-/
structure ProfileCustodyHistory where
  /-- Linear lease store with revocation tombstones. -/
  leases : LeaseStore := fun _ => none
  /-- Single-use refusal accounting history. -/
  charges : UPProtocol.Wires.Rpc.ChargeHistory := {}

/-- Post one profile charge for a refused frame identity into the tied plan's store, at most
once. -/
def ProfileCustodyHistory.post (h : ProfileCustodyHistory) (frameId : Nat) (p : Plan)
    (c : ProfileCharge) : ProfileCustodyHistory :=
  let d := UPProtocol.Wires.Rpc.debit p.key (callCause c.cause)
  { h with charges := UPProtocol.Wires.Rpc.postOnce h.charges frameId p d }

/-- Legal custody steps of the profile history. -/
inductive CustodyStep : ProfileCustodyHistory → ProfileCustodyHistory → Prop where
  /-- Install a newly borrowed lease. -/
  | install (h : ProfileCustodyHistory) (l : Lease) :
      CustodyStep h { h with leases := installLease h.leases l }
  /-- Release a lease by key. -/
  | release (h : ProfileCustodyHistory) (k : Key) (immediate : Bool) :
      CustodyStep h { h with leases := releaseInStore h.leases k immediate }
  /-- Post one profile charge. -/
  | charge (h : ProfileCustodyHistory) (frameId : Nat) (p : Plan) (c : ProfileCharge) :
      CustodyStep h (h.post frameId p c)

/-- Reachability under legal custody steps. -/
inductive CustodyReachable : ProfileCustodyHistory → ProfileCustodyHistory → Prop where
  /-- No step. -/
  | refl (h : ProfileCustodyHistory) : CustodyReachable h h
  /-- One more legal step. -/
  | step {h i j : ProfileCustodyHistory} :
      CustodyReachable h i → CustodyStep i j → CustodyReachable h j

end UPProtocol.Profile.Wires.Native
