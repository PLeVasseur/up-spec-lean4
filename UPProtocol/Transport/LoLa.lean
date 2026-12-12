import UPProtocol.Prelude

/-!
# LoLa version 02 sample envelope

Layout, representability, routing-hint obligations and overflow-free region admission.

* up-l1/bindings/lola/closed-set-memberships.adoc
  def~s2-n-lola-envelope-companion-items~1
* up-l1/bindings/lola/profile-and-sample-envelope.adoc
  dsn~up-transport-lola-envelope-layout~1, dsn~up-transport-lola-envelope-order~1
  dsn~up-transport-lola-header-field-unsigned~1, dsn~up-transport-lola-header-field-lsb-first~1
  dsn~up-transport-lola-envelope-identifier~1, dsn~up-transport-lola-envelope-reserved-bytes~1
  dsn~up-transport-lola-envelope-lengths~1, dsn~up-transport-lola-envelope-source-hint-placed~1
  dsn~up-transport-lola-envelope-sink-hint-placed~1, dsn~up-transport-lola-envelope-metadata-placed~1
  dsn~up-transport-lola-envelope-payload-placed~1, dsn~up-transport-lola-envelope-payload-length-placed~1
  dsn~up-transport-lola-envelope-payload-offset~1, dsn~up-transport-lola-envelope-version~1
  dsn~up-transport-lola-envelope-presence~1, dsn~up-transport-lola-empty-length-zero~1
  dsn~up-transport-lola-bytes-without-encoding~1, dsn~up-transport-lola-payload-aligned~1
  dsn~up-transport-lola-padding-ignored~1
* up-l1/bindings/lola/routing-hints-and-general-rules.adoc
  dsn~up-transport-lola-source-hint-content~1, dsn~up-transport-lola-sink-hint-content~1
  dsn~up-transport-lola-hint-utf8~1, dsn~up-transport-lola-source-hint-written~1
  dsn~up-transport-lola-sink-hint-written~1, dsn~up-transport-lola-sink-hint-empty-only~1
  dsn~up-transport-lola-hint-no-override~1, dsn~up-transport-lola-hint-parsed~1
  dsn~up-transport-lola-hint-use~1
* safety/requirements/up-rust/up-l1/bindings/lola/sample-envelope-and-refusals.adoc
  req~ssr-binding-lola-envelope-checks~1, req~ssr-binding-lola-check-identifier~1
  req~ssr-binding-lola-check-version~1, req~ssr-binding-lola-check-reserved~1
  req~ssr-binding-lola-check-extents~1, req~ssr-binding-lola-check-offset-overflow~1
  req~ssr-binding-lola-check-length-past-end~1, req~ssr-binding-lola-check-offset-past-end~1
  req~ssr-binding-lola-check-payload-overlap~1, req~ssr-binding-lola-check-limits~1
  req~ssr-binding-lola-check-metadata-limit~1, req~ssr-binding-lola-check-payload-limit~1
  req~ssr-binding-lola-check-hints~1, req~ssr-binding-lola-check-source-hint-readable~1
  req~ssr-binding-lola-check-sink-hint-readable~1, req~ssr-binding-lola-check-alignment~1
  req~ssr-binding-lola-checks-overflow-safe~1, req~ssr-binding-lola-refused-no-reach~1
-/

namespace UPProtocol.Transport.LoLa

/-- Lengths are natural numbers until field widths have been checked. -/
structure Fields where
  metadata : Nat
  payload : Nat
  offset : Nat
  sourceHint : Nat
  sinkHint : Nat
  deriving DecidableEq

/-- Little-endian low halfword, used for each hint length. -/
def half (n : Nat) : List UInt8 := [UInt8.ofNat n, UInt8.ofNat (n / 256)]

/-- Little-endian 32-bit metadata length, payload length or payload offset. -/
def word (n : Nat) : List UInt8 := half n ++ half (n / 65536)

/-- Fixed positions for the identifier, version, reserved bytes and five lengths
    or offsets. Use encode to check representability before emitting this layout. -/
def layout (h : Fields) : List UInt8 :=
  [0x55, 0x4C, 0x4F, 0x4C, 0x02, 0, 0, 0] ++
  word h.metadata ++ word h.payload ++ word h.offset ++ half h.sourceHint ++ half h.sinkHint

/-- The source hint always begins at sample byte 24. -/
theorem headerWidth (h : Fields) : (layout h).length = 24 := by rfl

/-- Reject out-of-range fields before any narrowing to bytes. -/
def widths (h : Fields) : Bool :=
  decide (h.metadata < 2^32 ∧ h.payload < 2^32 ∧ h.offset < 2^32 ∧
          h.sourceHint < 2^16 ∧ h.sinkHint < 2^16)

/-- Little-endian reconstruction of a two-byte field. -/
def readHalf (a b : UInt8) : Nat := a.toNat + 256 * b.toNat

/-- Read only an exact 24-byte header with the specified constant prefix. -/
def decode : List UInt8 → Option Fields
  | [0x55, 0x4C, 0x4F, 0x4C, 2, 0, 0, 0, a,b,c,d, e,f,g,h, i,j,k,l, m,n, p,q] =>
    some ⟨readHalf a b + 65536 * readHalf c d, readHalf e f + 65536 * readHalf g h,
      readHalf i j + 65536 * readHalf k l, readHalf m n, readHalf p q⟩
  | _ => none

/-- Recover a 16-bit value exactly from two little-endian bytes. -/
theorem halfExact (x : Nat) (bound : x < 2^16) :
    readHalf (UInt8.ofNat x) (UInt8.ofNat (x / 256)) = x := by
  simp [readHalf]
  omega

/-- Recover a 32-bit value exactly from its two little-endian halfwords. -/
theorem wordExact (x : Nat) (bound : x < 2^32) :
    readHalf (UInt8.ofNat x) (UInt8.ofNat (x / 256)) +
    65536 * readHalf (UInt8.ofNat (x / 65536)) (UInt8.ofNat (x / 65536 / 256)) = x := by
  simp [readHalf]
  omega

/-- In-range fields survive serialization and parsing without truncation. -/
theorem roundTrip (h : Fields) (ok : widths h) : decode (layout h) = some h := by
  simp only [widths, decide_eq_true_eq] at ok
  obtain ⟨a,b,c,d,e⟩ := ok
  simp [layout, word, half, decode, wordExact _ a, wordExact _ b, wordExact _ c,
    halfExact _ d, halfExact _ e]

/-- Outbound lengths come from canonical UTF-8 hint bytes and metadata.
    Basic URI syntax and canonical spelling belong to the URI formatter. -/
def encode (h : Fields) (hasSink encoded : Bool) : Option (List UInt8) :=
  if widths h ∧ h.sourceHint > 0 ∧ (h.sinkHint > 0 ↔ hasSink = true) ∧
      (encoded = false → h.payload = 0) then some (layout h) else none

/-- Emission requires a nonempty source and exactly the declared sink presence. -/
theorem hintsRequired (h : Fields) (sink encoded bytes)
    (ok : encode h sink encoded = some bytes) :
    h.sourceHint > 0 ∧ (h.sinkHint > 0 ↔ sink = true) := by
  unfold encode at ok
  split at ok <;> simp_all

/-- Sender and each receiver map the same sample, potentially at different bases. -/
structure Limits where
  sampleBytes : Nat
  metadataMax : Nat
  payloadMax : Nat
  alignment : Nat
  sender : Nat
  receivers : List Nat
  deriving DecidableEq

/-- Admission predicate on decoded lengths. Parser success is an input.
    Never use hint identity to decide a metadata match. -/
def fits (h : Fields) (r : Limits) (hintsReadable : Bool) : Bool :=
  decide (widths h ∧ hintsReadable ∧ 0 < h.sourceHint ∧
    0 < h.metadata ∧ h.metadata ≤ r.metadataMax ∧ h.payload ≤ r.payloadMax ∧
    24 + h.sourceHint + h.sinkHint + h.metadata ≤ h.offset ∧
    h.offset + h.payload ≤ r.sampleBytes ∧ 0 < r.alignment ∧
    (r.sender :: r.receivers).all (fun base => decide ((base + h.offset) % r.alignment = 0)))

/-- Both sequential bounds hold in mathematical arithmetic before slicing. -/
theorem noOverlap (h : Fields) (r : Limits) (parsed) (ok : fits h r parsed) :
    24 + h.sourceHint + h.sinkHint + h.metadata ≤ h.offset ∧
    h.offset + h.payload ≤ r.sampleBytes ∧ 24 ≤ r.sampleBytes := by
  simp only [fits, decide_eq_true_eq] at ok
  omega

/-- Sender alignment alone is insufficient, even when the payload is absent. -/
theorem everyMapping (h : Fields) (r : Limits) (parsed base) (ok : fits h r parsed)
    (m : base ∈ r.sender :: r.receivers) : (base + h.offset) % r.alignment = 0 := by
  simp only [fits, decide_eq_true_eq, List.all_eq_true] at ok
  exact ok.2.2.2.2.2.2.2.2.2 base m

private def exampleHeader : Fields := ⟨21, 10, 96, 24, 24⟩
private def maps : Limits := ⟨106, 21, 10, 8, 4096, [1024, 2048]⟩
#guard encode exampleHeader true true =
  some [0x55, 0x4C, 0x4F, 0x4C, 2, 0, 0, 0, 21,0,0,0, 10,0,0,0, 96,0,0,0, 24,0, 24,0]
#guard decode (layout exampleHeader) = some exampleHeader
#guard decode ((layout exampleHeader).set 4 1) = none
#guard encode {exampleHeader with sourceHint := 0} true true = none
#guard encode {exampleHeader with sinkHint := 65536} true true = none
#guard encode exampleHeader false true = none
#guard encode exampleHeader true false = none
#guard fits exampleHeader maps true
#guard !fits exampleHeader maps false
#guard !fits exampleHeader {maps with receivers := [1025]} true
#guard !fits {exampleHeader with offset := 88} maps true
#guard !fits exampleHeader {maps with sampleBytes := 105} true
#guard !fits {exampleHeader with metadata := 0} maps true

-- SPEC-GAP [L02-GAP-07]: Treat the envelope checklist in the restriction on
-- hint use as a positive validation gate, as in the explicit safety profile.
/-- Parse the actual prefix and check regions against the actual sample length.
    Hint syntax is provided by the URI parser, independently of routing identity. -/
def checkEnvelope (sample : List UInt8) (r : Limits) (parsed : Bool) : Option Fields := do
  let h ← decode (sample.take 24)
  if fits h {r with sampleBytes := sample.length} parsed then some h else none

/-- Even an overstated configuration cannot make out-of-sample bytes accessible. -/
theorem sampleBound (bytes : List UInt8) (r : Limits) (parsed h)
    (ok : checkEnvelope bytes r parsed = some h) : h.offset + h.payload ≤ bytes.length := by
  simp [checkEnvelope, Option.bind_eq_some_iff] at ok
  obtain ⟨_, good⟩ := ok
  exact (noOverlap _ _ _ good).2.1

private def sampleBytes :=
  layout exampleHeader ++ "//vehicle1/10AB/1/1/8001".toUTF8.data.toList ++
  "//vehicle1/10AC/1/1/8002".toUTF8.data.toList ++ List.replicate 34 (0 : UInt8)
#guard checkEnvelope sampleBytes maps true = some exampleHeader
#guard checkEnvelope (sampleBytes.take 105) maps true = none
#guard checkEnvelope (sampleBytes.set 5 1) maps true = none
#guard checkEnvelope (sampleBytes.take 23) maps true = none
#guard checkEnvelope sampleBytes maps false = none

end UPProtocol.Transport.LoLa
