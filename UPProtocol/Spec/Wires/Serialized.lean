import UPProtocol.Spec.Wires.Rpc
import UPProtocol.Spec.Wires.Slots
import UPProtocol.Spec.Wires.Xcdr

/-!
# Checked formats, storage and protected delivery

## Main definitions
send and read use fixed formats. receiveValue commits replay before inner decode.
receiveValueChecked also refuses input beyond the inner input bound, as checkReply does,
before the inner decoder is entered (receiveValueCheckedWith).
setupCheckBounded applies the target extent arithmetic to the whole composition ceiling.

## Main theorems
read_counted and committed_on_failure separate complete input from storage and replay.

## up-spec References
* up-l1/wires/serialized/format-and-encoding.adoc (req~wire-serialized-one-format~1,
  req~wire-serialized-largest-encoding-stated~1, req~wire-serialized-identifier-originatable~1)
* up-l1/wires/e2e/headers-and-records.adoc (req~wire-e2e-header-format-method~1,
  req~wire-e2e-serialized-distinct-encoding-id~1)
* up-l1/wires/e2e-profile-v1/common-header-and-crc.adoc (req~wire-e2e-common-length-value~1,
  req~wire-e2e-common-corrupt-excluded-combinations~1)
* up-l1/wires/e2e/frame-checks-and-refusals.adoc (req~wire-e2e-corrupt-first~1)
* up-l1/wires/xcdrv2/identity-versioning-and-examples.adoc
  (req~wire-xcdr2-identifier-not-other-format~2,
  req~wire-xcdr2-identifier-private-use-agreed-version~1)
* up-l1/wires/serialized/decoding-refusals-and-examples.adoc
  (req~wire-serialized-decode-input-only~1)
-/

namespace UPProtocol.Wires.Serialized

open E2E

/-- The four portable serialized-wire refusal causes. -/
inductive Failure where
  /-- Value outside the format. -/
  | unrepresentable
  /-- Insufficient route or write storage size. -/
  | tooLarge
  /-- Not a complete encoding. -/
  | invalidInput
  /-- Declared allocation failed. -/
  | allocationFailed
  deriving DecidableEq, Repr

/-- Status mapping at the Language Library boundary. -/
def Failure.status : Failure → UCode
  | .unrepresentable | .invalidInput => .invalidArgument
  | .tooLarge => .outOfRange
  | .allocationFailed => .resourceExhausted

/-- Protected send failures at the serialized boundary. Setup and sequence errors stay distinct. -/
def sendRefusal : SendError → Option Failure
  | .allocationFailed => some .allocationFailed
  | .unrepresentable => some .unrepresentable
  | .extent => some .tooLarge
  | _ => none

/-- Only inner decoding failures enter the serialized status mapping. -/
def readRefusal : Rpc.Failure → Option Failure
  | .allocationFailed => some .allocationFailed
  | .invalidInput => some .invalidInput
  | _ => none

/-- Two explicit example contracts. A raw string can encode a present empty value. -/
inductive Codec where
  /-- Four-byte LE length and exact body. -/
  | counted
  /-- All supplied bytes. -/
  | raw
  deriving DecidableEq, Repr

/-- A private agreement fixes the inner format, version and declared allocation sites. -/
structure Format where
  /-- Fixed wire grammar. -/
  codec : Codec
  /-- Deployment identifier. -/
  encoding : Nat
  /-- Declared format revision. -/
  version : Nat
  /-- Write allocation point exists. -/
  allocateWrite : Bool
  /-- Read allocation point exists. -/
  allocateRead : Bool
  deriving DecidableEq, Repr

/-- This deployment models version 1, with 0xF001 reserved locally for counted strings. -/
def approved (f : Format) : Bool :=
  decide (f.version = 1 ∧
    f.encoding = (if f.codec = .counted then 0xf001 else 0xf002))

/-- Four-byte LE byte count, checked before narrowing. -/
def render (k : Codec) (value : Bytes) : Option Bytes :=
  match k with
  | .raw => some value
  | .counted =>
    if value.length < 2^32 then some (writeLE 4 value.length ++ value) else none

/-- A complete parser checks the entire remaining slice before reserving a result. -/
def parse (k : Codec) (bs : Bytes) : Option Bytes :=
  match k with
  | .raw => some bs
  | .counted =>
    if 4 ≤ bs.length ∧ readLE (bs.take 4) = bs.length - 4 then some (bs.drop 4) else none

/-- Write grant with prior contents and an independent route size bound. -/
structure Grant where
  /-- Writable extent. -/
  capacity : Nat
  /-- Route payload ceiling. -/
  bound : Nat
  /-- Prior carrier contents. -/
  storage : Bytes
  deriving DecidableEq, Repr

/-- A send returns the entire grant. Only a committed prefix may be transmitted. -/
structure Write where
  /-- Carrier after finishing. -/
  storage : Bytes
  /-- Published prefix length on success. -/
  sent : Option Nat := none
  /-- Codec refusal if any. -/
  failure : Option Failure := none
  /-- Outstanding temporary allocation. -/
  held : Bool := false
  deriving Repr, DecidableEq

/-- Setup failure is outside the four codec statuses. Every failed write releases the grant. -/
def send (f : Format) (g : Grant) (value : Bytes) (available : Bool) : Option Write :=
  if !approved f then none
  else
    let bad := fun why => some (Write.mk g.storage none (some why) false)
    match render f.codec value with
    | none => bad .unrepresentable
    | some bs =>
      if bs.length > g.bound ∨ bs.length > g.capacity then bad .tooLarge
      else if f.allocateWrite && !available then bad .allocationFailed
      else some {storage := bs ++ g.storage.drop bs.length, sent := some bs.length}

/-- An owned value or a typed read refusal with cleanup and prior value preserved. -/
structure Read where
  /-- New owned bytes or preserved prior value. -/
  value : Bytes
  /-- Decode refusal if any. -/
  failure : Option Failure := none
  /-- Outstanding temporary allocation. -/
  held : Bool := false
  deriving Repr, DecidableEq

/-- Input admission is separate from parsing. Write capacity never constrains reads. -/
def read (f : Format) (enc : Nat) (input : Option Bytes) (prior : Bytes)
    (available : Bool) : Option Read := do
  guard (approved f ∧ f.encoding = enc)
  let bs ← input
  match parse f.codec bs with
  | none => return {value := prior, failure := some .invalidInput}
  | some value =>
    if f.allocateRead && !available then
      return {value := prior, failure := some .allocationFailed}
    return {value}

/-- An explicit resource boundary after XCDR2 byte acceptance. -/
def readXcdr (e : XCDR2.Endpoint) (bs : Bytes) (allocationAvailable : Bool) :
    Except Failure XCDR2.Value :=
  match XCDR2.decode e bs with
  | none => .error .invalidInput
  | some v => if allocationAvailable then .ok v else .error .allocationFailed

/-- A same-type inner wire. Functions and size claims are supplied by its format contract.
Output extent (`maximum`) and maximum admitted input (`maxInput`, e.g., for XCDR2 evolved
writers) are carried independently. -/
structure Contract (α : Type) where
  /-- Setup validation for the supplied grammar and version. -/
  valid : Bool
  /-- Agreed inner identifier. -/
  encoding : Nat
  /-- Minimum complete output extent, without the E2E header. -/
  minimum : Nat
  /-- Exact maximum output extent if the inner format declares one. -/
  maximum : Option Nat
  /-- Checked encoder. -/
  encode : α → Option Bytes
  /-- Whole-input decoder. -/
  decode : Bytes → Option α
  /-- Declared fallible encoding site. -/
  allocateWrite : Bool
  /-- Declared fallible decoding site. -/
  allocateRead : Bool
  /-- Maximum admitted inner input extent when evolution admits longer writers. -/
  maxInput : Option Nat := none
  /-- Finite maximum of a bounded variable-length grammar, if any. Distinct from
  `maximum`, the exact declared output ceiling used for exact sizing. -/
  grammarMax : Option Nat := none
  /-- Inner grammar identity, for the deployment's identifier assignment. -/
  grammar : Nat := 0
  /-- Inner grammar version. -/
  version : Nat := 0
  /-- Setup validation bound to an exact `(identifier, grammar, version)`. The contract's own
  claim is checked by `Contract.checked`, so rebinding `encoding`, `grammar` or `version` by a
  record update invalidates the evidence. -/
  binding : Rpc.Grammar

/-- Setup validity bound to the identity the contract actually states. -/
def Contract.checked {α : Type} (k : Contract α) : Bool :=
  k.valid && k.binding == ⟨k.encoding, k.grammar, k.version⟩

/-- Size classes of an inner format. -/
inductive SizeClass where
  /-- No finite grammar maximum. -/
  | unbounded
  /-- Variable length up to a finite maximum. -/
  | bounded (max : Nat)
  /-- Every encoding has this exact length. -/
  | fixed (size : Nat)
  deriving DecidableEq, Repr

/-- Classify a contract by its declared extents. -/
def Contract.sizeClass {α : Type} (k : Contract α) : SizeClass :=
  match k.maximum, k.grammarMax with
  | some n, _ => if k.minimum = n then .fixed n else .bounded n
  | none, some g => .bounded g
  | none, none => .unbounded

/-- Finite inner bound if the format has one. -/
def Contract.bound {α : Type} (k : Contract α) : Option Nat := k.maximum <|> k.grammarMax

/-- Effective maximum admitted inner input extent, falling back from explicit evolved-writer
maximum (`maxInput`) to declared writer output maximum (`maximum`) to finite grammar maximum
(`grammarMax`). -/
def Contract.effectiveMaxInput {α : Type} (k : Contract α) : Option Nat :=
  k.maxInput <|> k.maximum <|> k.grammarMax

/-- Grammar identity of the two example string codecs. -/
def Codec.grammar : Codec → Nat
  | .counted => 1
  | .raw => 2

/-- Wire identity of a detail format: identifier, grammar and version, excluding the local
allocation-site policy. -/
def Format.grammarId (f : Format) : Rpc.Grammar := ⟨f.encoding, f.codec.grammar, f.version⟩

/-- Both string grammars accept an empty value. Only counted strings need a length word. A
four-byte count admits bodies below `2^32`, and `render` writes every such body, so the counted
writer truthfully states its attainable largest encoding `4 + (2^32 - 1)` as `maximum`
(`req~wire-serialized-largest-encoding-stated~1`); raw has no count and no largest encoding. -/
def bytesContract (f : Format) : Contract Bytes :=
  let top := if f.codec = .counted then some (4 + (2^32 - 1)) else none
  { valid := approved f, encoding := f.encoding, minimum := if f.codec = .raw then 0 else 4
    maximum := top, encode := render f.codec, decode := parse f.codec
    allocateWrite := f.allocateWrite, allocateRead := f.allocateRead, maxInput := none
    grammarMax := top, grammar := f.codec.grammar, version := f.version, binding := f.grammarId }

/-- A string format on a route whose type bounds the value to `limit` octets: the encoder and
decoder refuse longer values. The largest output is the minimum framing plus `limit`, while
`grammarMax` still describes the underlying format. -/
def bytesContractUpTo (f : Format) (limit : Nat) : Contract Bytes :=
  let base := bytesContract f
  { base with
    valid := approved f && decide (f.codec = .raw ∨ limit < 2^32)
    maximum := some (base.minimum + limit)
    encode := fun v => if v.length ≤ limit then render f.codec v else none
    decode := fun bs => (parse f.codec bs).filter (·.length ≤ limit) }

/-- An XCDR2 adapter carries reader output extent (`maximum`) and largest admitted writer
input extent (`maxInput:= some (XCDR2.maxInput e)`) independently. -/
def xcdrContract (e : XCDR2.Endpoint) (id : Nat) (writeAlloc readAlloc : Bool) :
    Contract XCDR2.Value :=
  let outSize := XCDR2.extent e.reader
  let inMax := XCDR2.maxInput e
  { valid := XCDR2.ready e && decide (0xf000 ≤ id ∧ id ≤ 0xfffe), encoding := id
    minimum := outSize, maximum := some outSize, encode := XCDR2.encode e.maxSize e.reader
    decode := XCDR2.decode e, allocateWrite := writeAlloc, allocateRead := readAlloc
    maxInput := some inMax, grammar := 3, version := 2
    binding := ⟨id, 3, 2⟩ }

/-- Four-octet E2E header `Length` field capacity (`2^32 - 1` octets). -/
def maxHeaderLength : Nat := 2^32 - 1

/- The private-use predicate, grammar enumeration and exclusivity check live in the shared
registry layer (`UPProtocol.Wires.Rpc`) below both the native and the serialized consumers. -/
export Rpc (isPrivateId describedGrammars deploymentGrammars privateGrammarsConsistent)

/-- Deployment-level policy pairing the identifier registry with each outer serialized
composition's physical `P_max` ceiling (part of the serialized composition record) and any
standalone private-use format assignments. Local `routeBound` (`B`) stays per-route. -/
structure DeploymentPolicy where
  /-- Shared native and serialized composition identifier registry. -/
  deployment : Rpc.Deployment
  /-- Physical `P_max` per outer serialized composition identifier (`(outerId, P_max)`). -/
  ceilings : List (Nat × Nat)
  /-- Optional standalone private-use format assignments outside E2E compositions. -/
  standalone : List Rpc.Grammar := []
  deriving DecidableEq, Repr

/-- A deployment policy is valid when its registry and private assignments are consistent,
ceiling keys are unique and registered, and every recorded `P_max` fits `u32`. -/
def DeploymentPolicy.valid (pol : DeploymentPolicy) : Bool :=
  let outerIds := pol.deployment.serialized.map (·.1)
  pol.deployment.valid && privateGrammarsConsistent pol.deployment pol.standalone &&
    decide (pol.ceilings.map (·.1)).Nodup &&
    pol.ceilings.all (fun p => decide (p.1 ∈ outerIds ∧ p.2 ≤ maxHeaderLength))

/-- The same deployment binds native and serialized assignments. Error and control grammar
absence means header only, distinct from a present empty raw string. -/
structure Composition (α : Type) where
  /-- Success contract. -/
  inner : Contract α
  /-- Deployment scope. -/
  deployment : Rpc.Deployment
  /-- Distinct protected identifier. -/
  outer : Nat
  /-- Selected header at setup. -/
  kind : Kind
  /-- Format ceiling including header. -/
  maxExtent : Nat
  /-- Separate operational sending limit, possibly smaller. -/
  routeBound : Nat
  /-- Ordinary error body policy. -/
  errorDetail : Option Format := none
  /-- Advisory and final refusal body policy. -/
  controlDetail : Option Format := none
  /-- The deployment extent policy this route is checked against. Setup requires it to be
  valid, to govern exactly this deployment, and to register exactly `(outer, maxExtent)`, so
  every route sharing one policy and outer identifier uses one agreed `P_max`; there is no
  unchecked fallback. The local route bound `B` stays per route. -/
  policy : DeploymentPolicy

variable {α : Type}

/-- Validate an XCDR2 private-use identifier against one governing deployment agreement and any
additional standalone private bindings (`XV10`,
`req~wire-xcdr2-identifier-private-use-agreed-version~1`): the agreement must already assign
exactly `(id, XCDR2, version)`, and all assignments must stay consistent. A proposed binding that
merely does not collide is not an agreement. -/
def xcdrIdentifierValid (dep : Rpc.Deployment) (extra : List Rpc.Grammar)
    (id version : Nat) : Bool :=
  dep.valid && isPrivateId id && decide (⟨id, 3, version⟩ ∈ deploymentGrammars dep ++ extra) &&
    privateGrammarsConsistent dep extra

/-- The whole on-wire format the deployment must assign to the outer identifier: the inner
success grammar plus the presence and grammar of error and refusal detail. -/
def Composition.described (d : Composition α) : Rpc.Described :=
  ⟨d.inner.encoding, d.inner.grammar, d.inner.version,
    d.errorDetail.map Format.grammarId, d.controlDetail.map Format.grammarId⟩

/-- E2E declared maximum encoded length (`M + H`) when the inner wire states a finite largest
encoding `M`, or `none` when the inner wire states no finite maximum. -/
def Composition.declaredMaxLength (d : Composition α) : Option Nat :=
  d.inner.maximum.map (fun m => headerSize d.kind + m)

/-- Combined outer-extent admission ceiling: header `Length` capacity (`2^32 - 1`), the
composition's physical `P_max` (`d.maxExtent`), and the route's payload bound `B`
(`d.routeBound`). -/
def Composition.outerCeiling (d : Composition α) : Nat :=
  min (min maxHeaderLength d.maxExtent) d.routeBound

/-- Conservative physical bound of one body branch: `H` plus a finite body bound, or the outer
ceiling for an unbounded body, clamped to the outer ceiling `min(2^32 - 1, P_max, B)`. Clamping
can leave a value that no encoding reaches, so this is a bound, not a witnessed size. -/
def Composition.branchMax (d : Composition α) : Option Nat → Nat
  | some n => min d.outerCeiling (headerSize d.kind + n)
  | none => d.outerCeiling

/-- Conservative input bound of one detail branch: `H` alone when header only, otherwise `H` plus
the detail grammar's effective input bound (the outer ceiling when unbounded), clamped. -/
def Composition.detailInputMax (d : Composition α) : Option Format → Nat
  | none => min d.outerCeiling (headerSize d.kind)
  | some f => d.branchMax (bytesContract f).effectiveMaxInput

/-- Conservative output bound of one detail branch, as `detailInputMax` with the writer bound. -/
def Composition.detailOutputMax (d : Composition α) : Option Format → Nat
  | none => min d.outerCeiling (headerSize d.kind)
  | some f => d.branchMax (bytesContract f).bound

/-- Conservative admitted outer input bound on this route: the success branch
(`H + effectiveMaxInput`) and, on a response route, the maximum with the ordinary error and the
refusal (advisory and final) detail branches, each clamped to the outer ceiling, so every
admissible reply length is covered. It need not be the length of any valid frame (sparse
formats). The wire declaration `declaredMaxLength` (`M + H`) is separate. -/
def Composition.admittedInputMax (d : Composition α) : Nat :=
  let success := d.branchMax d.inner.effectiveMaxInput
  if d.kind = .response then
    max success (max (d.detailInputMax d.errorDetail) (d.detailInputMax d.controlDetail))
  else success

/-- Conservative writer output reservation on this route: the success branch (`H + bound`) and,
on a response route, the maximum with every detail branch, each clamped to the outer ceiling.
Every sent frame fits it, but it need not be a reachable send size. -/
def Composition.attainableOutputMax (d : Composition α) : Nat :=
  let success := d.branchMax d.inner.bound
  if d.kind = .response then
    max success (max (d.detailOutputMax d.errorDetail) (d.detailOutputMax d.controlDetail))
  else success

/-- Named setup refusal causes separating identifier conflicts, arithmetic overflow, four-octet
`Length` capacity, composition `P_max`, route minimum fit, and deployment ceiling policy. -/
inductive SetupError where
  /-- Inner contract failed its own setup validation. -/
  | innerInvalid
  /-- Deployment registry failed uniqueness, range, or private-identifier exclusivity. -/
  | deploymentInvalid
  /-- Outer identifier is not assigned to this composition's description in the deployment. -/
  | unassignedOuter
  /-- Outer identifier equals the inner format identifier. -/
  | outerEqualsInner
  /-- Checked `M + H` overflows the target's declared extent arithmetic. -/
  | extentArithmeticOverflow
  /-- Composition `P_max` or bounded `M + H` exceeds the four-octet `Length` capacity `2^32 - 1`. -/
  | lengthFieldOverflow
  /-- Bounded `M + H` or explicit evolved-writer input maximum exceeds composition `P_max`. -/
  | exceedsCompositionMax
  /-- Header plus minimum inner encoding exceeds `P_max` or the route payload bound `B`. -/
  | belowMinimum
  /-- Response detail format is unapproved or its minimum does not fit. -/
  | invalidDetail
  /-- Composition `P_max` conflicts with the deployment's recorded extent policy. -/
  | ceilingPolicyMismatch
  deriving DecidableEq, Repr

/-- Structural serialized composition setup, independent of the extent policy. Keeps four length
quantities separate: grammar maximum (`grammarMax`), declared writer output maximum
(`maximum`, mapped to `M + H` and checked independently against arithmetic overflow,
`2^32 - 1`, and `P_max`), evolved-writer admitted input (`maxInput`), and local route payload
bound `B` (`routeBound`). The shared registry check enforces deployment-wide private-identifier
exclusivity across native, outer, inner, error and control formats. -/
def structuralCheck (d : Composition α) (extentLimit : Option Nat := none) :
    Except SetupError Unit :=
  let h := headerSize d.kind
  let detailOK := fun f : Format =>
    approved f && decide (h + (bytesContract f).minimum ≤ d.maxExtent ∧
      h + (bytesContract f).minimum ≤ d.routeBound)
  if !d.inner.checked then .error .innerInvalid
  else if !d.deployment.valid then .error .deploymentInvalid
  else if !d.deployment.assigns d.outer d.described then .error .unassignedOuter
  else if d.outer = d.inner.encoding then .error .outerEqualsInner
  else if d.maxExtent > maxHeaderLength then .error .lengthFieldOverflow
  else if d.inner.maximum.any (fun m => extentLimit.any (fun lim => decide (h + m > lim))) then
    .error .extentArithmeticOverflow
  else if d.inner.maximum.any (fun m => decide (h + m > maxHeaderLength)) then
    .error .lengthFieldOverflow
  else if d.inner.maximum.any (fun m => decide (h + m > d.maxExtent)) then
    .error .exceedsCompositionMax
  else if d.inner.maxInput.any (fun inMax => decide (h + inMax > maxHeaderLength)) then
    .error .lengthFieldOverflow
  else if d.inner.maxInput.any (fun inMax => decide (h + inMax > d.maxExtent)) then
    .error .exceedsCompositionMax
  else if h + d.inner.minimum > d.maxExtent ∨ h + d.inner.minimum > d.routeBound then
    .error .belowMinimum
  else if d.kind == .response && !(d.errorDetail.all detailOK && d.controlDetail.all detailOK) then
    .error .invalidDetail
  else .ok ()

/-- The public extent-policy check of one route against a deployment policy: the policy is
valid (registry, standalone private grammars, unique registered `u32` ceilings) and governs this
route's deployment, and it registers exactly `(outer, maxExtent)`. -/
def policyCheck (pol : DeploymentPolicy) (d : Composition α) : Except SetupError Unit :=
  if !(pol.valid && d.deployment == pol.deployment) then .error .deploymentInvalid
  else if !pol.ceilings.contains (d.outer, d.maxExtent) then .error .ceilingPolicyMismatch
  else .ok ()

/-- Checked operational setup: the structural checks, then the route's own extent policy
(`policyCheck d.policy`). Every operational send and receive requires it, so no route operates
with a `P_max` other than the one its policy registers for its outer identifier. -/
def setupCheck (d : Composition α) (extentLimit : Option Nat := none) :
    Except SetupError Unit := do
  structuralCheck d extentLimit
  policyCheck d.policy d

/-- Boolean summary of the checked operational setup. -/
def setup (d : Composition α) : Bool := (setupCheck d).isOk

/-- Validate composition setup against a given deployment extent policy fixing `P_max` per
outer ID, in the one canonical order shared with `setupCheck`: the structural checks first, then
the policy check. On a route's own policy it is `setupCheck` itself, so the two entry points can
never name different refusals for the same dual fault. -/
def setupUnderPolicy (pol : DeploymentPolicy) (d : Composition α)
    (extentLimit : Option Nat := none) : Except SetupError Unit := do
  structuralCheck d extentLimit
  policyCheck pol d

/-- Checked setup with the target's extent arithmetic applied to the whole composition ceiling.
The held `structuralCheck` compares `extentLimit` only with a bounded inner `M + H`, so an
unbounded inner wire whose input bound or ceiling `P_max` exceeds the target's arithmetic passes
it. After `setupCheck`, every admitted extent (bounded `M + H`, input bound, minimum) is at most
`d.maxExtent`, so requiring `d.maxExtent ≤ extentLimit` bounds them all. -/
def setupCheckBounded (d : Composition α) (extentLimit : Option Nat := none) :
    Except SetupError Unit := do
  setupCheck d extentLimit
  if extentLimit.any (fun lim => decide (d.maxExtent > lim)) then
    throw .extentArithmeticOverflow

/-- Conservative outer extent reserved for sending: the writer output bound over every body
branch the route can send, each clamped to the composition ceiling, header `Length` capacity and
route bound. A model bound, not a witnessed frame size. -/
def reservation (d : Composition α) : Nat := d.attainableOutputMax

/-- Checked body construction. A declared write failure produces no bytes. -/
def encodeBody (k : Contract α) (value : α) (available : Bool) : Except SendError Bytes := do
  let some bs := k.encode value | throw .unrepresentable
  if bs.length < k.minimum || k.maximum.any (fun n => bs.length > n) then throw .extent
  if k.allocateWrite && !available then throw .allocationFailed
  return bs

/-- Validation precedes publication. An exhausted declared site is not malformed input. -/
def decodeBody (k : Contract α) (bs : Bytes) (available : Bool) : Except Rpc.Failure α :=
  match k.decode bs with
  | none => .error .invalidInput
  | some v =>
    if k.allocateRead && !available then .error .allocationFailed else .ok v

/-- A response carries a success value or the applicable optional error/control detail. -/
inductive Body (α : Type) where
  /-- Ordinary successful value. -/
  | value (v : α)
  /-- Body of an error or refusal answer. -/
  | detail (bytes : Option Bytes)

/-- A valid tuple chooses its own grammar independently of the inner success type. -/
def details (d : Composition α) (result : Nat) : Option Format :=
  if result = 1 then d.errorDetail else d.controlDetail

/-- Response creation has no counter. A failed allocation yields no partial payload. -/
def emitReply (d : Composition α) (r : Reply) (input : Body α) (available : Bool) :
    Except SendError Bytes := do
  if !setup d || d.kind != .response then throw .encoding
  r.checkFields
  let bs ← match r.result, input with
    | 0, .value v => encodeBody d.inner v available
    | 0, .detail _ | _, .value _ => throw .response
    | _, .detail v =>
      match details d r.result, v with
      | none, none => pure []
      | some f, some bytes => encodeBody (bytesContract f) bytes available
      | _, _ => throw .response
  if 48 + bs.length > reservation d then throw .extent
  let front ← replyHeader r (48 + bs.length)
  return front ++ writeBE 8 (crc (front ++ bs)).toNat ++ bs

/-- Conservative input bound of the branch a verified row selects: success or its detail. -/
def Composition.rowInputMax (d : Composition α) (row : Nat) : Nat :=
  if row = 0 then d.branchMax d.inner.effectiveMaxInput else d.detailInputMax (details d row)

/-- Refusal order on one tied reply. A sender outside the declared-sender membership is
refused first, with no later encoding or payload check
(`req~wire-e2e-data-id-undeclared-source-no-later-encoding-check~1`). The complete extent then
meets the physical ceiling `min(2^32 - 1, P_max, B)` (`.encoding`). Integrity and the excluded
row and body combinations come next: a forbidden body is corrupt at every length and whatever
data ID its declared sender names
(`req~wire-e2e-common-corrupt-excluded-combinations~1`, `req~wire-e2e-corrupt-first~1`). Only
an intact frame binds its source: an unbindable source with an undeclared Data-ID is refused as
undeclared before the identity mismatch (`req~wire-e2e-undeclared-before-mismatch~1`). Then
numerical identity, echo and status. Only then is the selected grammar validated: a body beyond
its branch bound, or not a complete encoding, is malformed input (`.invalidInput`). The RPC
header is the 48-byte method header (`req~wire-e2e-header-format-method~1`) and `Length`
carries the complete extent (`req~wire-e2e-common-length-value~1`). -/
def checkReply (c : Rpc.Client) (d : Composition α) (p : Rpc.Packet) (available : Bool) :
    Except Rpc.Failure (Rpc.Outcome α) := do
  if !setup d || d.kind != .response then throw .setup
  if !member c.plan p.sender then throw .invalidMetadata
  if p.bytes.length > d.outerCeiling then throw .encoding
  let body := p.bytes.drop 48
  let row := field p.bytes 29 1
  let detail := details d row
  let allowed := row == 0 || detail.isSome || body.isEmpty
  if !integrity .response p.bytes body allowed then throw (.wire .corrupt)
  let .bound n := bindSource c.plan p.sender |
    throw ((unboundFault c.plan (field p.bytes 0 4)).elim .invalidMetadata .wire)
  if let some why := classifyID n (field p.bytes 0 4) then throw (.wire why)
  if let some why := Rpc.checkEcho ⟨c.clientID,c.sent,p.outer⟩ p.bytes then throw why
  if p.bytes.length > d.rowInputMax row then throw .invalidInput
  if row = 0 then return .value (← decodeBody d.inner body available)
  let decoded ← detail.mapM (fun f => decodeBody (bytesContract f) body available)
  if row = 1 then return .ordinary ((UCode.ofNat? (field p.bytes 30 2)).getD .unknown) decoded
  let kind := field p.bytes 32 1
  return if row = 2 then .finalRejection kind else .advisory kind

/-- Post-judgment result. A failed inner read publishes no value and preserves replay. -/
structure Delivery (α : Type) where
  /-- Committed table and wire decision. -/
  receipt : Replay.Receipt
  /-- Inner read only on successful E2E delivery. -/
  readback : Option (Except Rpc.Failure α)
  /-- One route debit and disposition on refusal. -/
  charge : Option Rpc.Charge
  /-- Common gates actually entered. -/
  gates : List Rpc.Gate

/-- Inner processing is reachable only from the successful commit branch. A frame longer than
the composition ceiling stops at the encoding stage before the replay commit. -/
def ingress (d : Composition α) (t : Replay.Table) (a : Replay.Arrival) (outer : Nat)
    (present : Bool) : Rpc.Screen Replay.Receipt :=
  Rpc.screen t.plan a.sender (fun _ => a.onTime) (fun _ => present && outer == d.outer)
    (fun _ =>
      if !setup d || d.kind != Replay.incoming t.plan.key then ⟨t,.setup⟩
      else if a.payload.length > d.outerCeiling then ⟨t,.encoding⟩
      else Replay.receive t a)

/-- Preserve the original table on every early failure. -/
def receiptOf (t : Replay.Table) : Rpc.Screen Replay.Receipt → Replay.Receipt
  | .missing => ⟨t,.membership⟩
  | .expired => ⟨t,.ttl⟩
  | .unprotected => ⟨t,.unprotected⟩
  | .checked r => r

/-- Single route refusal name. Lock contention has no counter judgment. -/
def stopped : Replay.Stage → Option Rpc.Failure
  | .setup => some .setup
  | .membership => some .membership
  | .metadata => some .invalidMetadata
  | .ttl => some .ttl
  | .encoding => some .encoding
  | .unprotected => some .unprotected
  | .integrity why => some (.wire why)
  | .contended => some (.replay .contended)
  | .committed j => j.refusal.map Rpc.Failure.replay
  | .acquired => none

/-- A decode error is charged to the element, never a second wire judgment. -/
def receiveValue (d : Composition α) (t : Replay.Table) (a : Replay.Arrival)
    (outer : Nat) (present available : Bool) : Delivery α :=
  let q := ingress d t a outer present
  let r := receiptOf t q
  let readback := match r.stage with
    | .committed j =>
      if j.refusal.isSome then none
      else some (decodeBody d.inner (a.payload.drop (headerSize d.kind)) available)
    | _ => none
  let cause := match readback with
    | some (.error why) => some why
    | _ => stopped r.stage
  ⟨r,readback,cause.map (Rpc.debit t.plan.key),q.trace⟩

/-- Checked serialized receive core over an explicit inner decoder `dec`. It runs `ingress` and
`receiptOf` exactly as `receiveValue` does. Only in the committed, refusal-free branch does it
test the inner input bound (`d.branchMax d.inner.effectiveMaxInput`), as `checkReply` does, and
only a frame within that bound reaches `dec`. A frame beyond it is refused as `.invalidInput`
and charged once to the element without entering the decoder, so no decoder reserves storage on
the strength of input beyond the admitted bound and a relabeled decoder cannot widen it
(`req~wire-serialized-invalid-input-refused~1`,
`req~wire-serialized-decode-reservation-bounded~1`). -/
def receiveValueCheckedWith (dec : Bytes → Except Rpc.Failure α) (d : Composition α)
    (t : Replay.Table) (a : Replay.Arrival) (outer : Nat) (present : Bool) : Delivery α :=
  let q := ingress d t a outer present
  let r := receiptOf t q
  let readback := match r.stage with
    | .committed j =>
      if j.refusal.isSome then none
      else if a.payload.length > d.branchMax d.inner.effectiveMaxInput then
        some (.error .invalidInput)
      else some (dec (a.payload.drop (headerSize d.kind)))
    | _ => none
  let cause := match readback with
    | some (.error why) => some why
    | _ => stopped r.stage
  ⟨r,readback,cause.map (Rpc.debit t.plan.key),q.trace⟩

/-- Checked serialized receive: `receiveValueCheckedWith` over the inner contract's
`decodeBody`. The receipt, its replay commit, the gates and every outcome within the inner input
bound are those of `receiveValue`; a committed, refusal-free frame beyond the bound is refused
as `.invalidInput` before `decodeBody` is entered. -/
def receiveValueChecked (d : Composition α) (t : Replay.Table) (a : Replay.Arrival)
    (outer : Nat) (present available : Bool) : Delivery α :=
  receiveValueCheckedWith (fun bs => decodeBody d.inner bs available) d t a outer present

/-- Invalid setup cannot reserve. Any later failure consumes the reserved counter. -/
def sendProtected (d : Composition α) (s : Sender) (v : α) (available : Bool) :
    Sender × Except SendError Bytes :=
  if !setup d || d.kind == .response then (s,.error .encoding)
  else match reserve s with
    | .error why => (s,.error why)
    | .ok locked =>
      let fail := fun why => ({locked with busy := false}, Except.error why)
      match encodeBody d.inner v available with
      | .error why => fail why
      | .ok bs =>
        let n := headerSize d.kind + bs.length
        if n > reservation d then fail .extent
        else finish locked (d.kind == .request) (some bs)

/-- A failed tie cannot report an outcome or change the reused call. -/
structure Response (α : Type) where
  /-- Updated call including terminal timeout. -/
  update : Rpc.Update
  /-- Accepted result or a named refusal after correlation. -/
  result : Option (Except Rpc.Failure (Rpc.Outcome α))
  /-- One disposition for the entire refused frame. -/
  charge : Option Rpc.Charge
  /-- Ordered trace after a successful tie. -/
  gates : List Rpc.Gate

/-- Correlation and raw admission precede both the clock and all codec work. The time gate keeps
call expiry, clock failure, response age and operation expiry distinct ; only the first
two end the call, and acceptance is judged at the completion instant against `D`. A failed
call-clock read is call expiry, not a message refusal, and posts no frame debit. -/
def receiveReplyClocked (c : Rpc.Client) (tie : Rpc.Tenure) (d : Composition α)
    (pkt : Rpc.Packet) (k : Rpc.Clocks) (available : Bool) : Response α :=
  match Rpc.correlate c tie with
  | none => ⟨{call := c},none,none,[]⟩
  | some token =>
    let v := fun (_ : Unit) => Rpc.timeVerdict c.deadline k
    let q := Rpc.screen c.plan pkt.sender (fun _ => v () == .onTime)
      (fun _ => pkt.present && pkt.encoding == d.outer)
      (fun _ => checkReply c d pkt available)
    let result := match q with
      | .missing => .error .membership
      | .expired => .error (v ()).failure
      | .unprotected => .error .unprotected
      | .checked result => result
    let charge := match result with
      | .error why => if why.chargesFrame then some (Rpc.debit c.plan.key why) else none
      | .ok _ => none
    ⟨Rpc.step c k.wall (.arrival token result),some result,charge,q.trace⟩

/-- Serialized reply reception with the arrival claim taken atomically and threaded through:
`Rpc.acquireClaim` publishes the reservation, raw admission, the time gate and the codec run under
the held claim, and `Rpc.commitHeld` consumes the held token on the claimed state, releasing the
reservation on every exit. Its observable result is that of `receiveReplyClocked`. -/
def receiveReplyClaimed (c : Rpc.Client) (tie : Rpc.Tenure) (d : Composition α)
    (pkt : Rpc.Packet) (k : Rpc.Clocks) (available : Bool) : Response α :=
  match Rpc.acquireClaim c tie with
  | none => ⟨{call := c},none,none,[]⟩
  | some ⟨held, token⟩ =>
    let v := fun (_ : Unit) => Rpc.timeVerdict held.deadline k
    let q := Rpc.screen held.plan pkt.sender (fun _ => v () == .onTime)
      (fun _ => pkt.present && pkt.encoding == d.outer)
      (fun _ => checkReply c d pkt available)
    let result := match q with
      | .missing => .error .membership
      | .expired => .error (v ()).failure
      | .unprotected => .error .unprotected
      | .checked result => result
    let charge := match result with
      | .error why => if why.chargesFrame then some (Rpc.debit held.plan.key why) else none
      | .ok _ => none
    ⟨Rpc.commitHeld held k.wall (.arrival token result),some result,charge,q.trace⟩

/-- Shared post-commit body check for a receipt already judged and committed: a body beyond the
inner input bound (`d.branchMax d.inner.effectiveMaxInput`) is refused as `.invalidInput` without
entering the decoder; otherwise the inner contract decodes the body once. It adds no replay
update and no debit of its own, so a caller decoding an already judged receipt reuses it
(`req~wire-serialized-invalid-input-refused~1`,
`req~wire-serialized-decode-reservation-bounded~1`). -/
def decodeChecked (d : Composition α) (payload : Bytes) (available : Bool) :
    Except Rpc.Failure α :=
  if payload.length > d.branchMax d.inner.effectiveMaxInput then .error .invalidInput
  else decodeBody d.inner (payload.drop (headerSize d.kind)) available

/-- Receive with only a readable wall bound and no separate response-age or operation check. -/
def receiveReply (c : Rpc.Client) (tie : Rpc.Tenure) (d : Composition α)
    (pkt : Rpc.Packet) (now : Nat) (available : Bool) : Response α :=
  receiveReplyClocked c tie d pkt ⟨some now, none, none, true⟩ available

end UPProtocol.Wires.Serialized
