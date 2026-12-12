import UPProtocol.Prelude

/-!
# Addresses, canonical text and directional filters
`basics/uri.adoc` — `dsn~uri-data-model-implemented~1`, `dsn~uri-host-only~3`,
`dsn~uri-entity-instance-id~2`, `dsn~uri-path-mapping~4`, `dsn~uri-pattern-matching~4`.
`basics/uattributes.adoc` — `dsn~up-attributes-publish-source~3`,
`dsn~up-attributes-request-sink~3`, `dsn~up-attributes-response-sink~3`.
The descriptor is fixed to the separate type and instance fields in
`up-core-api/uprotocol/v1/uri.proto`. Width checking precedes semantic validation.
-/

namespace UPProtocol.Basics

/-- A sixteen-bit identifier. Arithmetic for input validation takes place before narrowing. -/
abbrev Id16 := Fin 65536

/-- A data-model address or pattern, including the local authority represented by "". -/
structure UUri where
  authority_name : String
  ue_type_id : Id16
  ue_instance_id : Id16
  ue_version_major : Fin 256
  resource_id : Id16
  deriving DecidableEq, Repr

namespace UUri

/-- An authority filter that includes the local authority. -/
def anyAuthority := "*"

/-- Wildcard for each of the type, instance and resource fields independently. -/
def anyId : Id16 := 0xFFFF

/-- Major-version wildcard. -/
def anyVersion : Fin 256 := 0xFF

/-- The unrestricted filter. -/
def all : UUri := ⟨anyAuthority, anyId, anyId, anyVersion, anyId⟩

/-- Reject any over-wide scalar from the current descriptor. Zero instance still decodes. -/
def fromFields? (host : String) (t i v r : Nat) : Option UUri :=
  if h : t < 65536 ∧ i < 65536 ∧ v < 256 ∧ r < 65536 then
    some ⟨host, ⟨t, h.1⟩, ⟨i, h.2.1⟩, ⟨v, h.2.2.1⟩, ⟨r, h.2.2.2⟩⟩
  else none

/-- No out-of-width integer can be hidden by a successful decode. -/
theorem widths (a : String) (t i v r : Nat) :
    (fromFields? a t i v r).isSome = true ↔ t < 65536 ∧ i < 65536 ∧ v < 256 ∧ r < 65536 := by
  unfold fromFields?
  split <;> simp_all

private def hostChar (c : Char) : Bool :=
  c.isLower || c.isDigit || "-._~".toList.contains c

private def ipv4Tail (s : String) : Bool :=
  let octets := s.splitOn "."
  octets.length == 4 && octets.all fun x =>
    x.length ≤ 3 && (x.length == 1 || !x.startsWith "0") &&
    x.toNat?.any (· < 256)

private def h16 (s : String) : Bool :=
  !s.isEmpty && s.length ≤ 4 && s.toList.all Char.isHexDigit

-- A final dotted quad consumes two groups. Compression must replace at least one.
private def groups (s : String) (allowV4 : Bool) : Option Nat := do
  if s.isEmpty then return 0
  let parts := s.splitOn ":"
  let last ← parts.getLast?
  guard (parts.dropLast.all h16)
  if h16 last then return parts.length
  guard (allowV4 && ipv4Tail last)
  return parts.length + 1

private def ipv6 (s : String) : Bool :=
  match s.splitOn "::" with
  | [full] => groups full true == some 8
  | [left, right] => (groups left false).any fun l => (groups right true).any (l + · < 8)
  | _ => false

private def ipvFuture (s : String) : Bool :=
  let version := (s.drop 1).toString.takeWhile Char.isHexDigit
  let tail := (s.drop (version.toString.length + 1)).toString
  (s.startsWith "v" || s.startsWith "V") && !version.isEmpty &&
    tail.startsWith "." && tail.length > 1 &&
    (tail.drop 1).toString.toList.all fun c =>
      hostChar c || c.isUpper || "!$&'()*+,;=:".toList.contains c

/-- Nonempty host grammar, including RFC 3986 IP literals. IPv4 also fits lc-unreserved. -/
def hostOnly (s : String) : Bool :=
  if s.startsWith "[" && s.endsWith "]" then
    let inside := ((s.drop 1).dropEnd 1).toString
    ipv6 inside || ipvFuture inside
  else s == anyAuthority || (!s.isEmpty && s.toList.all hostChar)

/-- Checked construction and use allow the local authority and patterns, but instance zero fails. -/
def wellFormed (u : UUri) : Bool :=
  u.authority_name.length ≤ 128 && (u.authority_name.isEmpty || hostOnly u.authority_name) &&
    u.ue_instance_id != 0

private def hex (n : Nat) := (String.ofList (Nat.toDigits 16 n)).toUpper

/-- Preferred absolute spelling, preserving the authority and dropping redundant leading zeros. -/
def canonical? (u : UUri) : Option String := do
  guard u.wellFormed
  let host := if u.authority_name.isEmpty then "" else "//" ++ u.authority_name
  let path := [hex u.ue_type_id.val, hex u.ue_instance_id.val,
               hex u.ue_version_major.val, hex u.resource_id.val]
  return "up:" ++ host ++ "/" ++ String.intercalate "/" path

/-- Canonicality is relative to a checked data-model address. -/
def isCanonical (u : UUri) (text : String) : Bool := u.canonical? == some text

private def segment? (s : String) (width : Nat) : Option Nat := do
  guard (!s.isEmpty && s.length ≤ width && s.toList.all Char.isHexDigit)
  return s.toList.foldl (fun n c =>
    let digit := if c.isDigit then c.toNat - '0'.toNat else c.toUpper.toNat - 'A'.toNat + 10
    16 * n + digit) 0

/-- Parse absolute or relative references. A present empty host differs from an absent host. -/
def parse? (text : String) : Option UUri := do
  let body := if (text.take 3).toString.toLower == "up:" then (text.drop 3).toString else text
  let (host, parts) ← match body.splitOn "/" with
    | "" :: "" :: h :: path => if h.isEmpty then none else some (h, path)
    | "" :: path => some ("", path)
    | _ => none
  let [t, i, v, r] := parts | none
  let u ← fromFields? host (← segment? t 4) (← segment? i 4) (← segment? v 2) (← segment? r 4)
  guard u.wellFormed
  return u

/-- Every value that has a canonical spelling satisfies the checked-use invariants. -/
theorem canonical_checked (u : UUri) (s : String) (h : u.isCanonical s = true) :
    u.wellFormed = true := by
  cases hw : u.wellFormed
  · simp [isCanonical, canonical?, hw, guard, failure, Alternative.failure] at h
  · rfl

/-- Resource zero is the reply or notification endpoint. -/
def reply (u : UUri) : Prop := u.resource_id.val = 0

/-- RPC method interval. -/
def method (u : UUri) : Prop := 1 ≤ u.resource_id.val ∧ u.resource_id.val ≤ 0x7FFF

/-- Event interval, excluding the resource wildcard. -/
def topic (u : UUri) : Prop := 0x8000 ≤ u.resource_id.val ∧ u.resource_id.val ≤ 0xFFFE

instance (u : UUri) : Decidable u.reply := by unfold reply; infer_instance
instance (u : UUri) : Decidable u.method := by unfold method; infer_instance
instance (u : UUri) : Decidable u.topic := by unfold topic; infer_instance

/-- Every resource belongs to one of the three disjoint roles or is the wildcard. -/
theorem resource_partition (u : UUri) :
    (u.reply ∨ u.method ∨ u.topic ∨ u.resource_id = anyId) ∧
    ¬(u.reply ∧ u.method) ∧ ¬(u.method ∧ u.topic) ∧ ¬(u.reply ∧ u.topic) ∧
    (u.resource_id = anyId ↔ ¬(u.reply ∨ u.method ∨ u.topic)) := by
  simp only [reply, method, topic, anyId, Fin.ext_iff]
  omega

/-- Concrete means there is no wildcard, independently of checked-use validity. -/
def Concrete (u : UUri) : Prop :=
  u.authority_name ≠ anyAuthority ∧ u.ue_type_id ≠ anyId ∧ u.ue_instance_id ≠ anyId ∧
    u.ue_version_major ≠ anyVersion ∧ u.resource_id ≠ anyId

instance (u : UUri) : Decidable u.Concrete := by unfold Concrete; infer_instance

/-- OCL matching tests the wildcard on the pattern side only. -/
def Matches (p c : UUri) : Prop :=
  (p.authority_name = anyAuthority ∨ p.authority_name = c.authority_name) ∧
  (p.ue_type_id = anyId ∨ p.ue_type_id = c.ue_type_id) ∧
  (p.ue_instance_id = anyId ∨ p.ue_instance_id = c.ue_instance_id) ∧
  (p.ue_version_major = anyVersion ∨ p.ue_version_major = c.ue_version_major) ∧
  (p.resource_id = anyId ∨ p.resource_id = c.resource_id)

instance (p c : UUri) : Decidable (p.Matches c) := by unfold Matches; infer_instance

/-- Executable subscription filter. -/
def accepts (p c : UUri) : Bool := decide (p.Matches c)

/-- The executable decision is sound and complete for the five field tests. -/
theorem accepts_iff (p c : UUri) : p.accepts c = true ↔ p.Matches c := by
  simp [accepts]

/-- Every pattern matches itself, including patterns with wildcards. -/
theorem reflexive (u : UUri) : u.accepts u = true := by
  simp [accepts_iff, Matches]

/-- The all-wildcard pattern includes even a local candidate. -/
theorem universal (c : UUri) : all.accepts c = true := by
  simp [accepts_iff, Matches, all]

/-- A concrete filter accepts exactly the identical candidate. -/
theorem concrete_exact (p c : UUri) (hp : p.Concrete) : p.accepts c = true ↔ p = c := by
  rcases hp with ⟨ha, ht, hi, hv, hr⟩
  cases p
  cases c
  simp_all [accepts_iff, Matches]

/-- A candidate cannot override a fixed resource by offering a wildcard. -/
theorem resource_mismatch (p c : UUri) (hp : p.resource_id ≠ anyId)
    (hne : p.resource_id ≠ c.resource_id) : p.accepts c = false := by
  simp [accepts, Matches, hp, hne]

private def localMethod : UUri := ⟨"", 0xC0, 1, 3, 0xF1⟩

#guard fromFields? "" 1 0 0 0 = some ⟨"", 1, 0, 0, 0⟩
#guard !(UUri.mk "" 1 0 0 0).wellFormed
#guard fromFields? "" 65536 1 0 0 = none
#guard fromFields? "" 1 65536 1 0 = none
#guard fromFields? "" 1 1 256 0 = none
#guard fromFields? "" 1 1 1 65536 = none
#guard parse? "/00c0/0001/03/00f1" = some localMethod
#guard localMethod.isCanonical "up:/C0/1/3/F1"
#guard !localMethod.isCanonical "up:/00C0/1/3/f1"
#guard parse? "up:///C0/1/3/F1" = none
#guard parse? "up://VCU.example/C0/1/3/F1" = none
#guard parse? "/00001/1/3/F1" = none
#guard parse? "/1/0/3/F1" = none
#guard parse? "/1/1/3/F1?x" = none
#guard parse? "//vcu.example/B10/10A2/1A/8000" = some ⟨"vcu.example", 0xB10, 0x10A2, 0x1A, 0x8000⟩
#guard hostOnly "[::ffff:192.0.2.1]" && hostOnly "[v1.a:b]"
#guard !hostOnly "[1::2::3]" && !hostOnly "[1:2:3:4:5:6:7:8::]" && !hostOnly "[::1]:80"
#guard ({ localMethod with authority_name := String.ofList (List.replicate 128 'a') }).wellFormed
#guard !({ localMethod with authority_name := String.ofList (List.replicate 129 'a') }).wellFormed
#guard all.accepts localMethod && !localMethod.accepts all
#guard !localMethod.accepts { localMethod with ue_instance_id := anyId }
#guard !localMethod.accepts { localMethod with authority_name := "*" }
#guard !localMethod.accepts { localMethod with resource_id := 0xFFFF }
#guard ({ localMethod with resource_id := 0x7FFF }).method
#guard ({ localMethod with resource_id := 0x8000 }).topic
#guard ({ localMethod with resource_id := 0xFFFE }).topic
#guard ¬all.topic

end UUri
end UPProtocol.Basics
