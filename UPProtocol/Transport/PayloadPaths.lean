import UPProtocol.Prelude

/-!
# Payload paths and adapter admission

Classic sends, explicit route preparation and preservation at the Classic boundary.

* up-l1/utransport.adoc
  req~utransport-send-preserve-data~2, req~utransport-send-preserve-payload~1
  dsn~utransport-send-error-invalid-parameter~2, dsn~utransport-send-unrepresentable-not-handed-over~1
  dsn~utransport-send-refusal-order~1, dsn~utransport-send-refusal-order-out-of-range~1
  dsn~utransport-send-refusal-order-earlier-preserved~1, dsn~utransport-send-refusal-order-earlier-cause~1
* up-l1/payload-paths/classic-coexistence-and-crossings.adoc
  req~sdk-owned-frame-adapter~1, req~sdk-owned-frame-adapter-payload-presence~1
  req~sdk-owned-frame-adapter-payload-bytes~1, req~sdk-owned-frame-adapter-payload-encoding~1
  req~sdk-owned-frame-classic-apis~1, req~sdk-owned-frame-classic-no-stand-in~1
  req~sdk-owned-frame-owned-frame-not-through-classic~1, req~sdk-owned-frame-adapter-ownership~1
  req~sdk-owned-frame-adapter-lifetime~1, req~sdk-owned-frame-adapter-allocation~1
  req~sdk-owned-frame-adapter-no-route-form-change~1, req~sdk-owned-frame-adapter-no-route-heap-class-change~1
  req~sdk-owned-frame-adapter-no-route-guarantee-change~1, req~sdk-owned-frame-adapter-errors~1
* up-l1/payload-paths/shared-sets.adoc
  def~sdk-adapter-truncation-guard-set~1, def~sdk-pluggable-wire-adapter-full-set~1
* up-l1/utransport-zerocopy/overview-slots-and-send.adoc
  req~utransport-zerocopy-prepare-refuses-unserved~1, req~utransport-zerocopy-prepare-unserved-invalid-argument~1
  req~utransport-zerocopy-prepare-property-failed-precondition~1, req~utransport-zerocopy-prepare-no-substitute~1
  req~utransport-zerocopy-prepare-wire-name-not-refused~1
* up-l1/utransport-owned/overview-and-send.adoc
  req~utransport-owned-prepare-refuses-unserved~1, req~utransport-owned-prepare-unserved-invalid-argument~1
  req~utransport-owned-prepare-property-failed-precondition~1, req~utransport-owned-prepare-no-substitute~1
  req~utransport-owned-prepare-wire-name-not-refused~1
* up-l1/bindings/common.adoc
  req~binding-common-complement-route-refusal-code~1, req~binding-lending-producer-extent-no-weaker-path-substitute~1
* up-l1/payload-paths/crossing-refusals-and-route-forms.adoc
  req~sdk-owned-frame-adapter-unsupported-refused~1, req~sdk-owned-frame-adapter-native-refused~1
  req~sdk-owned-frame-adapter-native-from-refused~1, req~sdk-owned-frame-adapter-conversion-refused~1
  req~sdk-owned-frame-adapter-decode-refused~1, req~sdk-owned-frame-adapter-reencode-refused~1
  req~sdk-owned-frame-adapter-properties-refused~1, req~sdk-owned-frame-adapter-no-handle-pass~1
  req~sdk-owned-frame-adapter-no-borrowing-message~1, req~sdk-owned-frame-adapter-frame-to-classic-copy~1
  req~sdk-owned-frame-adapter-frame-to-classic-copy-stated~1, req~sdk-owned-frame-adapter-frame-to-classic-copy-owned~1
  req~sdk-owned-frame-adapter-refused-stays~1, req~sdk-owned-frame-adapter-no-weaker-form~1
-/

namespace UPProtocol.Transport

/-- An immutable message snapshot. Attributes stand for the remaining protobuf fields.
    In particular, payload absence differs from a present, zero-byte payload. -/
structure Message where
  attributes : List UInt8
  encoding : Option UInt32
  payload : Option (List UInt8)
  deriving DecidableEq

/-- The Classic validation and intrinsic-domain gate before handover. The contract
    supplies any refusal that precedes mapping, including its concrete cause. -/
def classic (m : Message) (valid representable : Bool)
    (prior : Option (UCode × String)) : Except (UCode × String) Message :=
  if !valid then .error (.invalidArgument, "validation")
  else match prior with
    | some cause => .error cause
    | none => if representable then .ok m else .error (.outOfRange, "mapping")

/-- Validation wins even if mapping and other checks would also fail. -/
theorem validationFirst (m : Message) (fits : Bool) (prior) :
    classic m false fits prior = .error (.invalidArgument, "validation") := by rfl

/-- An unrepresentable valid message never reaches handover, even with a prior fault. -/
theorem noCoercion (m x : Message) (prior) : classic m true false prior ≠ .ok x := by
  cases prior <;> simp [classic]

private def sample : Message := ⟨[2], some 1, some []⟩
#guard (classic sample true true none).toOption = some sample
#guard (classic sample true false none).toOption = none
#guard (classic sample false false (some (.unavailable, "link"))).toOption = none

/-- Storage and wire format are independent choices. -/
inductive Storage where
  | owned | zeroCopy
  deriving DecidableEq

/-- Both frame transports can use either representation. -/
inductive Wire where
  | native | serialized
  deriving DecidableEq

/-- A frame declaration fixes storage, wire, heap class and requested guarantees. -/
structure Route where
  storage : Storage
  wire : Wire
  heap : HeapClass
  guarantees : List String
  deriving DecidableEq

/-- The Classic API has no frame route. -/
inductive Path where
  | classic
  | frame (route : Route)
  deriving DecidableEq

/-- Binding preparation, after comparing settings with capabilities. Each input
    names the first failed check of that kind, if any. Later library gates are separate. -/
def prepare (r : Route) (unsupported missingBacking : Option String) :
    Except (UCode × String) Route :=
  match unsupported, missingBacking with
  | some name, _ => .error (.invalidArgument, name)
  | none, some name => .error (.failedPrecondition, name)
  | none, none => .ok r

/-- A binding can neither switch wire nor weaken a setting on acceptance. -/
theorem exactPreparation (r chosen : Route) (s b : Option String) :
    prepare r s b = .ok chosen ↔ s = none ∧ b = none ∧ r = chosen := by
  cases s <;> cases b <;> simp [prepare]

private def route : Route := ⟨.owned, .serialized, .class1NoHeap, ["bounded"]⟩
#guard (prepare route none none).toOption = some route
#guard (prepare {route with storage := .zeroCopy, wire := .native} none none).toOption.isSome
#guard (prepare route (some "alignment") none).toOption = none
#guard (prepare route none (some "mapping")).toOption = none

/-- A directed crossing has exactly one frame endpoint. -/
inductive Direction where
  | toClassic | toFrame
  deriving DecidableEq

/-- Evidence supplied by the adapter for this message, direction and route. -/
structure Crossing where
  direction : Direction
  route : Route
  selected : Bool
  supported : Bool
  conversion : Bool
  decode : Bool
  reencode : Bool
  identity : Bool
  ownership : Bool
  lifetime : Bool
  allocation : Bool
  errors : Bool
  classicCopyDeclared : Bool
  deriving DecidableEq

/-- Reasons are observable. Simultaneous triggers permit any true reason. -/
inductive Refusal where
  | unsupported | nativeSource | nativeTarget | conversion | decode | reencode
  | identity | ownership | lifetime | allocation | errors | missingCopy
  deriving DecidableEq

/-- Compute the complete list of actual triggers. A declared copy means a detached
    Classic-owned value. Message values have no handles or borrowed storage. -/
def reasons (c : Crossing) : List Refusal :=
  let native := c.route.wire = Wire.native
  let checks : List (Bool × Refusal) :=
    [(!(c.selected && c.supported), .unsupported),
     (decide (native ∧ c.direction = .toClassic), .nativeSource),
     (decide (native ∧ c.direction = .toFrame), .nativeTarget),
     (c.conversion, .conversion), (c.decode, .decode), (c.reencode, .reencode),
     (!c.identity, .identity), (!c.ownership, .ownership), (!c.lifetime, .lifetime),
     (!c.allocation, .allocation), (!c.errors, .errors),
     (decide (c.direction = .toClassic) && !c.classicCopyDeclared, .missingCopy)]
  (checks.filter Prod.fst).map Prod.snd

/-- Refusal keeps the original owner. Success gives the exact value to the new owner. -/
structure Receipt where
  owner : Path
  message : Message
  refusal : Option Refusal
  deriving DecidableEq

/-- The sending side of this attempt. -/
def giver (c : Crossing) : Path :=
  if c.direction = .toClassic then .frame c.route else .classic

/-- The other side, using the very same route declaration. -/
def destination (c : Crossing) : Path :=
  if c.direction = .toClassic then .classic else .frame c.route

/-- A deterministic implementation chooses the first actual refusal in table order. -/
def cross (c : Crossing) (m : Message) : Receipt :=
  match (reasons c).head? with
  | some why => ⟨giver c, m, some why⟩
  | none => ⟨destination c, m, none⟩

/-- Every triggered refusal keeps the message and names a real cause. -/
theorem noDegradation (c : Crossing) (m : Message) (blocked : reasons c ≠ []) :
    ∃ why ∈ reasons c, cross c m = ⟨giver c, m, some why⟩ := by
  cases h : reasons c with
  | nil => contradiction
  | cons why rest => exact ⟨why, List.mem_cons_self, by simp [cross, h]⟩

/-- No successful transfer changes attributes, bytes, presence, encoding or route. -/
theorem exactTransfer (c : Crossing) (m : Message) (ok : (cross c m).refusal = none) :
    cross c m = ⟨destination c, m, none⟩ := by
  unfold cross at *
  split at ok <;> simp_all

/-- Acceptance is equivalent to all compatibility checks, including both directions
    of native refusal and the extra copy obligation on entry to Classic. -/
theorem compatible (c : Crossing) (m : Message) :
    (cross c m).refusal = none ↔
      c.selected ∧ c.supported ∧ c.route.wire = .serialized ∧
      !c.conversion = true ∧ !c.decode = true ∧ !c.reencode = true ∧
      c.identity ∧ c.ownership ∧ c.lifetime ∧ c.allocation ∧ c.errors ∧
      (c.direction = .toClassic → c.classicCopyDeclared) := by
  have clean : (cross c m).refusal = none ↔ reasons c = [] := by
    cases h : reasons c <;> simp [cross, h]
  rw [clean]
  simp only [reasons, List.map_eq_nil_iff, List.filter_eq_nil_iff]
  cases c.direction <;> cases c.route.wire <;>
    simp [and_assoc]

/-- A native frame never crosses, in either direction. -/
theorem nativeRefused (c : Crossing) (m : Message) (h : c.route.wire = .native) :
    (cross c m).refusal ≠ none := by
  simp [compatible, h]

private def adapter : Crossing :=
  ⟨.toClassic, route, true, true, false, false, false, true, true, true, true, true, true⟩
#guard cross adapter sample = ⟨.classic, sample, none⟩
#guard (cross {adapter with classicCopyDeclared := false} sample).refusal = some .missingCopy
#guard (cross {adapter with route := {route with wire := .native}} sample).refusal = some .nativeSource
#guard (cross {adapter with decode := true, errors := false} sample).refusal = some .decode
#guard (cross {adapter with selected := false} sample).owner = .frame route

end UPProtocol.Transport
