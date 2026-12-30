-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Spec.Wires.Xcdr
import UPProtocol.Spec.Wires.Serialized
import UPProtocol.Spec.Basics.UAttributes

/-!
# Interoperable OMG XCDR2 wire format (`PLAIN_CDR2` and `D_CDR2`)

## Main definitions
* `Xcdr2Mode` selects among the four authorized OMG DDS-XTypes 1.3 representations
  (`00 06` `CDR2_BE`, `00 07` `CDR2_LE`, `00 08` `D_CDR2_BE`, `00 09` `D_CDR2_LE`),
  while explicitly refusing `@mutable` `PL_CDR2` (`00 0A`/`00 0B`).
* `encodeUuid`/`decodeUuid`, `encodeUri`/`decodeUri`, and `encodeAttributes`/`decodeAttributes`
  model OMG IDL4 `@final` `PLAIN_CDR2` metadata envelopes with byte-4 alignment origin,
  max 4-byte alignment, NUL-counted UTF-8 strings, and inline 1-byte `@optional` presence flags.
* `rawOfDecoded`, `toDecoded`, `decodeCheckedUri`, and `decodeCheckedAttributes` bridge
  losslessly into wire-agnostic `UPProtocol.Basics` validation.
* `EnvelopeIds`, `interopDeploymentValid`, `payloadEncodingValid`, and `payloadEncodingAgreed`
  enforce pairwise-distinct private-use envelope identifiers and reject JSON (`3`) payload
  negotiation.
* `InteropEndpoint`, `validateEndpoint`, `encodePayload`, `decodePayload`, `readInteropPayload`,
  `interopMaxInput`, and `interopPayloadContract` provide both closed-writer and bounded
  open-suffix `@appendable` payload evolution in big- and little-endian byte orders.

## Main theorems
See `UPProtocol.Thm.Wires.XcdrInterop` for encapsulation/mode separation, byte-4 alignment and
padding irrelevance, string and envelope round-trips, closed-reader refinement, evolution bounds,
and `Serialized.Composition` extent soundness.

## up-spec References
* OMG DDS-XTypes 1.3 §7.4.1.1.5, §7.4.3.2.2 Table 37, §7.4.3.5.3 Rules 3 & 16,
  §7.6.3.1.2 Table 60.
* up-l1/wires/xcdrv2/types-and-encoding-headers.adoc (`req~wire-xcdr2-no-byte-choice~1`).
* up-l1/wires/xcdrv2/encoding-body-and-length.adoc (`req~wire-xcdr2-alignment~2`).
* up-l1/wires/xcdrv2/type-evolution.adoc (`req~wire-xcdr2-fewer-fields-defaulted~3`).
* basics/payload_encoding_registry.adoc (private-use `0xF000..0xFFFE`, contract `0`, JSON `3`).
-/

namespace UPProtocol.Wires.XcdrInterop

/-! ## Endianness, OMG XCDR2 representation modes and error types -/

/-- Byte order for multi-octet XCDR2 scalars and length prefixes. -/
inductive Endian where
  /-- Most-significant octet first (network byte order). -/
  | big
  /-- Least-significant octet first. -/
  | little
  deriving DecidableEq, Repr

/-- The four authorized OMG DDS-XTypes 1.3 XCDR2 representation modes. -/
inductive Xcdr2Mode where
  /-- `CDR2_BE` (`00 06`): `@final` big-endian `PLAIN_CDR2` with no `DHEADER`. -/
  | plainFinalBe
  /-- `CDR2_LE` (`00 07`): `@final` little-endian `PLAIN_CDR2` with no `DHEADER`. -/
  | plainFinalLe
  /-- `D_CDR2_BE` (`00 08`): `@appendable` big-endian `D_CDR2` with 4-byte BE `DHEADER`. -/
  | delimitedAppendableBe
  /-- `D_CDR2_LE` (`00 09`): `@appendable` little-endian `D_CDR2` with 4-byte LE `DHEADER`. -/
  | delimitedAppendableLe
  deriving DecidableEq, Repr

/-- Byte order selected by a fixed XCDR2 mode. -/
def Xcdr2Mode.endian : Xcdr2Mode → Endian
  | .plainFinalBe | .delimitedAppendableBe => .big
  | .plainFinalLe | .delimitedAppendableLe => .little

/-- Whether the mode uses a 4-byte `DHEADER` delimiter (`D_CDR2` vs `PLAIN_CDR2`). -/
def Xcdr2Mode.isDelimited : Xcdr2Mode → Bool
  | .plainFinalBe | .plainFinalLe => false
  | .delimitedAppendableBe | .delimitedAppendableLe => true

/-- Big-endian 2-octet OMG encapsulation identifier (`bytes 0..1`). -/
def Xcdr2Mode.encapId : Xcdr2Mode → Bytes
  | .plainFinalBe => [0, 0x06]
  | .plainFinalLe => [0, 0x07]
  | .delimitedAppendableBe => [0, 0x08]
  | .delimitedAppendableLe => [0, 0x09]

/-- Minimum complete header size in octets (`4` for `PLAIN_CDR2`, `8` for `D_CDR2`). -/
def Xcdr2Mode.minHeaderSize (m : Xcdr2Mode) : Nat :=
  if m.isDelimited then 8 else 4

/-- Relative alignment position at the start of the body, measured from byte 4. -/
def Xcdr2Mode.bodyOrigin (m : Xcdr2Mode) : Nat :=
  if m.isDelimited then 4 else 0

/-- `@final` `PLAIN_CDR2` mode corresponding to `e`. -/
def plainMode : Endian → Xcdr2Mode
  | .big => .plainFinalBe
  | .little => .plainFinalLe

/-- `@appendable` `D_CDR2` mode corresponding to `e`. -/
def delimitedMode : Endian → Xcdr2Mode
  | .big => .delimitedAppendableBe
  | .little => .delimitedAppendableLe

/-- Whether the 2-byte encapsulation identifier names unsupported `@mutable` `PL_CDR2`. -/
def isMutablePlCdr2 (hdr : Bytes) : Bool :=
  hdr == [0, 0x0A] || hdr == [0, 0x0B]

/-- Explicit decode refusal causes for OMG XCDR2 frames, strings, envelopes and payloads. -/
inductive DecodeError where
  /-- Input ended before a required header, length prefix, padding gap or field completed. -/
  | truncated
  /-- Frame announces unsupported `@mutable` `PL_CDR2` (`00 0A` or `00 0B`). -/
  | unsupportedMutablePlCdr2
  /-- Frame encapsulation identifier does not match the endpoint's fixed mode. -/
  | encapsulationMismatch
  /-- Total frame length is not a multiple of four octets. -/
  | misaligned
  /-- Frame length does not match header, delimiter and trailing pad count. -/
  | lengthMismatch
  /-- Frame extent exceeds the configured local or target size ceiling. -/
  | exceedsMaxSize
  /-- Unconsumed octets remain after parsing the declared structure. -/
  | trailingBytes
  /-- Boolean or `@optional` presence octet is outside `{0x00, 0x01}`. -/
  | invalidBoolean
  /-- Counted string declared byte length `0` (missing mandatory NUL terminator). -/
  | invalidStringZeroLength
  /-- Counted string is not terminated by `0x00`. -/
  | invalidStringMissingNul
  /-- Counted string contains an interior `0x00` octet before the terminator. -/
  | invalidStringInteriorNul
  /-- Counted string payload is not valid UTF-8. -/
  | invalidStringUtf8
  /-- Counted string content exceeds its declared maximum byte length. -/
  | stringTooLong
  /-- Writer body length is not admitted by the endpoint configuration. -/
  | unadmittedWriter
  /-- Unknown trailing `@appendable` suffix exceeds `maxSkipBytes`. -/
  | unknownSuffixTooLong
  /-- Shorter writer omitted a field marked `mandatory`. -/
  | missingMandatoryField
  /-- Shorter writer body ended mid-gap or mid-field instead of at a clean member boundary. -/
  | partialMember
  /-- Declared allocation site failed after wire validation succeeded. -/
  | allocationFailed
  deriving DecidableEq, Repr

/-- Status code mapping for `DecodeError` at the Language Library boundary (`stringTooLong`
maps to `ResourceExhausted`, matching `Basics.Envelope.textBudget`). -/
def DecodeError.status : DecodeError → UCode
  | .allocationFailed | .stringTooLong => .resourceExhausted
  | .exceedsMaxSize => .outOfRange
  | _ => .invalidArgument

/-- Explicit setup refusal causes with deterministic precedence (`emptyDimension` and
`bodyTooLarge` before `invalidDefault`). -/
inductive SetupError where
  /-- Schema declares an array dimension of `0`. -/
  | emptyDimension
  /-- Computed body length overflows the 32-bit unsigned `DHEADER` range (`≥ 2^32`). -/
  | bodyTooLarge
  /-- A field's declared `defaultBits` fails `XCDR2.validBits`. -/
  | invalidDefault
  /-- Schema exceeds the effective member-count cap (`≤ 268,402,688`). -/
  | memberCapExceeded
  /-- Field name does not match OMG IDL4 identifier syntax `[A-Za-z][A-Za-z0-9_]*`. -/
  | invalidLabel
  /-- Two fields collide under ASCII case-insensitive comparison. -/
  | duplicateLabel
  /-- Frame or admitted input extent exceeds the configured target extent limit. -/
  | extentExceedsTarget
  /-- Frame or admitted input extent exceeds the endpoint `maxSize`. -/
  | extentExceedsMaxSize
  /-- `@final` `PLAIN_CDR2` mode forbids evolution alternatives and open-suffix skip. -/
  | finalModeDisallowsEvolution
  /-- A declared writer alternative is incompatible with the reader schema. -/
  | incompatibleWriter
  /-- Two distinct declared writer signatures share the same `DHEADER` body length. -/
  | ambiguousWriterLength
  deriving DecidableEq, Repr

/-! ## Word serialization, byte-4 alignment origin and framing -/

/-- Serialize an unsigned integer across `w` octets in byte order `e`. -/
def writeWord (e : Endian) (w n : Nat) : Bytes :=
  match e with
  | .big => writeBE w n
  | .little => writeLE w n

/-- Interpret wire octets as an unsigned integer in byte order `e`. -/
def readWord (e : Endian) (bs : Bytes) : Nat :=
  match e with
  | .big => readBE bs
  | .little => readLE bs

/-- Serialize a two's-complement signed 32-bit integer in byte order `e`. -/
def writeI32 (e : Endian) (v : Int32) : Bytes :=
  writeWord e 4 v.toBitVec.toNat

/-- Interpret 4 wire octets as a two's-complement signed 32-bit integer in byte order `e`. -/
def readI32 (e : Endian) (bs : Bytes) : Int32 :=
  Int32.ofBitVec (BitVec.ofNat 32 (readWord e bs))

/-- XCDR2 alignment width capped at 4 octets (DDS-XTypes 1.3 §7.4.3.2.2 Table 37). -/
def alignOf (w : Nat) : Nat := min 4 w

/-- Internal alignment padding octets needed to advance `relPos` to a multiple of `align`. -/
def alignGap (relPos align : Nat) : Nat := (align - relPos % align) % align

/-- Emit alignment gap octets supplied by `gapFill`, followed by `payload`. -/
def emitAlignedWith (gapFill : Nat → Nat → Bytes) (relPos align : Nat)
    (payload : Bytes) : Bytes :=
  gapFill relPos align ++ payload

/-- Zero-octet alignment gap generator used by canonical XCDR2 encoders. -/
def zeroGap (relPos align : Nat) : Bytes :=
  List.replicate (alignGap relPos align) 0

/-- Skip alignment padding from `relPos` to `align` and extract `width` octets. -/
def takeAligned (relPos align width : Nat) (rem : Bytes) :
    Except DecodeError (Bytes × Nat × Bytes) :=
  let g := alignGap relPos align
  if rem.length < g + width then .error .truncated
  else
    let afterGap := rem.drop g
    .ok (afterGap.take width, relPos + g + width, afterGap.drop width)

/-- Complete frame extent in octets for a body of length `bodyLen` under `mode`. -/
def extentForBody (mode : Xcdr2Mode) (bodyLen : Nat) : Nat :=
  mode.minHeaderSize + bodyLen + XCDR2.padding bodyLen

/-- Construct a frame with explicit option octets and trailing EOF padding octets.
The low 2 bits of `opt1` encode `XCDR2.padding body.length`; the upper 6 bits come from
`opt1High` and `opt0` is preserved verbatim. -/
def frameModeWith (mode : Xcdr2Mode) (opt0 opt1High : Octet) (body eofPad : Bytes) : Bytes :=
  let pad := XCDR2.padding body.length
  let opt1 := (opt1High &&& 0xFC) ||| BitVec.ofNat 8 pad
  let hdr := mode.encapId ++ [opt0, opt1]
  let delim := if mode.isDelimited then writeWord mode.endian 4 body.length else []
  hdr ++ delim ++ body ++ eofPad

/-- Construct a canonical XCDR2 frame with zero `opt0`, exact `opt1` pad count, optional
`DHEADER`, body and zero-initialized trailing EOF padding. -/
def frameMode (mode : Xcdr2Mode) (body : Bytes) : Bytes :=
  frameModeWith mode 0 0 body (List.replicate (XCDR2.padding body.length) 0)

/-- Validate the encapsulation header, optional `DHEADER`, alignment, length and ceiling,
returning the isolated body slice with zero overread and deterministic error precedence:
1. `bs.length < 4` → `.truncated`
2. `00 0A` / `00 0B` → `.unsupportedMutablePlCdr2`
3. Wrong encapsulation ID → `.encapsulationMismatch`
4. Delimited `bs.length < 8` → `.truncated`
5. Extent, alignment and `maxSize` checks. -/
def extractFrame (mode : Xcdr2Mode) (maxSize : Nat) (bs : Bytes) :
    Except DecodeError Bytes :=
  if bs.length < 4 then .error .truncated
  else
    let id := bs.take 2
    if isMutablePlCdr2 id then .error .unsupportedMutablePlCdr2
    else if id ≠ mode.encapId then .error .encapsulationMismatch
    else
      let pad := XCDR2.trailer bs
      if mode.isDelimited then
        if bs.length < 8 then .error .truncated
        else
          let dheader := readWord mode.endian ((bs.drop 4).take 4)
          if bs.length ≠ 8 + dheader + pad then .error .lengthMismatch
          else if bs.length % 4 ≠ 0 then .error .misaligned
          else if bs.length > maxSize then .error .exceedsMaxSize
          else .ok ((bs.drop 8).take dheader)
      else
        if bs.length % 4 ≠ 0 then .error .misaligned
        else if 4 + pad > bs.length then .error .lengthMismatch
        else if bs.length > maxSize then .error .exceedsMaxSize
        else .ok ((bs.drop 4).take (bs.length - 4 - pad))

/-! ## NUL-counted UTF-8 strings -/

/-- Lossless conversion from wire octets (`BitVec 8`) to `UInt8`. -/
def octetsToUInt8 (bs : Bytes) : List UInt8 :=
  bs.map fun b => UInt8.ofNat b.toNat

/-- Lossless conversion from `UInt8` bytes to wire octets (`BitVec 8`). -/
def uint8ToOctets (bs : List UInt8) : Bytes :=
  bs.map fun b => BitVec.ofNat 8 b.toNat

/-- Strict UTF-8 decoding of wire octets into a Lean `String`. -/
def utf8ToString? (bs : Bytes) : Option String :=
  String.fromUTF8? ⟨(octetsToUInt8 bs).toArray⟩

/-- UTF-8 encoding of a Lean `String` into wire octets. -/
def stringToUtf8 (s : String) : Bytes :=
  uint8ToOctets s.toUTF8.toList

/-- Representability predicate for a NUL-counted XCDR2 string bounded by `maxBytes`. -/
def validStringForEncode (maxBytes : Nat) (s : String) : Bool :=
  let bs := stringToUtf8 s
  !bs.contains 0 && decide (bs.length ≤ maxBytes ∧ bs.length + 1 < 256 ^ 4)

/-- Encode a NUL-counted string at `relPos` using gap generator `gapFill` with zero
eager post-string padding. -/
def encodeStringWith (gapFill : Nat → Nat → Bytes) (e : Endian) (relPos : Nat)
    (s : String) : Bytes :=
  let bs := stringToUtf8 s
  emitAlignedWith gapFill relPos 4 (writeWord e 4 (bs.length + 1) ++ bs ++ [0])

/-- Canonical NUL-counted UTF-8 string encoder at `relPos` (zero gap bytes). -/
def encodeStringRaw (e : Endian) (relPos : Nat) (s : String) : Bytes :=
  encodeStringWith zeroGap e relPos s

/-- Checked NUL-counted UTF-8 string encoder enforcing `maxBytes` and NUL-freeness. -/
def encodeString (e : Endian) (relPos maxBytes : Nat) (s : String) : Option Bytes :=
  if validStringForEncode maxBytes s then some (encodeStringRaw e relPos s) else none

/-- Decode a NUL-counted UTF-8 string at `relPos`, enforcing `n > 0`, exact trailing `0x00`,
no interior `0x00`, `n - 1 ≤ maxBytes`, and strict UTF-8. -/
def decodeStringAt (e : Endian) (relPos maxBytes : Nat) (rem : Bytes) :
    Except DecodeError (String × Nat × Bytes) :=
  match takeAligned relPos 4 4 rem with
  | .error err => .error err
  | .ok (lenBytes, pos1, rem1) =>
    let n := readWord e lenBytes
    if n = 0 then .error .invalidStringZeroLength
    else if rem1.length < n then .error .truncated
    else
      let raw := rem1.take n
      let rest := rem1.drop n
      let content := raw.take (n - 1)
      let nulByte := (raw.drop (n - 1)).headD 1
      if nulByte ≠ 0 then .error .invalidStringMissingNul
      else if content.contains 0 then .error .invalidStringInteriorNul
      else if n - 1 > maxBytes then .error .stringTooLong
      else match utf8ToString? content with
        | none => .error .invalidStringUtf8
        | some s => .ok (s, pos1 + n, rest)

/-! ## OMG IDL4 `@final` metadata envelopes (`UUID`, `UUri`, `UAttributes`) -/

/-- Default maximum byte count for unbounded string fields (`token`, `traceparent`) in
`UAttributes` envelopes. -/
def defaultMaxStringBytes : Nat := 4096

/-- Default frame size limit (`2^32 - 1`) for standalone envelope decoders. -/
def defaultMaxEnvelopeBytes : Nat := 2 ^ 32 - 1

/-- Encode an `@optional` `PLAIN_CDR2` field: 1-byte `is_present` (`0` or `1`), followed by
the member value only when present (no alignment emitted for absent members). -/
def encodeOptAt {α : Type} (relPos : Nat) (opt : Option α) (enc : Nat → α → Bytes) : Bytes :=
  match opt with
  | none => [0]
  | some v => 1 :: enc (relPos + 1) v

/-- Decode an `@optional` `PLAIN_CDR2` field: read 1-byte `is_present` and reject any octet
outside `{0x00, 0x01}` with `.invalidBoolean`. -/
def decodeOptAt {α : Type} (relPos : Nat) (rem : Bytes)
    (dec : Nat → Bytes → Except DecodeError (α × Nat × Bytes)) :
    Except DecodeError (Option α × Nat × Bytes) :=
  match rem with
  | [] => .error .truncated
  | b :: rest =>
    if b = 0 then .ok (none, relPos + 1, rest)
    else if b = 1 then
      match dec (relPos + 1) rest with
      | .error err => .error err
      | .ok (v, pos1, rem1) => .ok (some v, pos1, rem1)
    else .error .invalidBoolean

/-- Encode `uprotocol::v1::UUID` (`uint64 msb; uint64 lsb`) at `relPos` using `gapFill`. -/
def encodeUuidWith (gapFill : Nat → Nat → Bytes) (e : Endian) (relPos : Nat)
    (id : Basics.UUID) : Bytes :=
  let b1 := emitAlignedWith gapFill relPos 4 (writeWord e 8 id.msb.val)
  let b2 := emitAlignedWith gapFill (relPos + b1.length) 4 (writeWord e 8 id.lsb.val)
  b1 ++ b2

/-- Canonical `UUID` body encoder at `relPos`. -/
def encodeUuidAt (e : Endian) (relPos : Nat) (id : Basics.UUID) : Bytes :=
  encodeUuidWith zeroGap e relPos id

/-- Decode `uprotocol::v1::UUID` starting at `relPos`. -/
def decodeUuidAt (e : Endian) (relPos : Nat) (rem : Bytes) :
    Except DecodeError (Basics.UUID × Nat × Bytes) :=
  match takeAligned relPos 4 8 rem with
  | .error err => .error err
  | .ok (bMsb, pos1, rem1) =>
    match takeAligned pos1 4 8 rem1 with
    | .error err => .error err
    | .ok (bLsb, pos2, rem2) =>
      .ok (⟨Fin.ofNat (2 ^ 64) (readWord e bMsb), Fin.ofNat (2 ^ 64) (readWord e bLsb)⟩,
        pos2, rem2)

/-- Encode a standalone `@final` `PLAIN_CDR2` `UUID` envelope (`00 06` BE / `00 07` LE, 20 B). -/
def encodeUuid (e : Endian) (id : Basics.UUID) : Bytes :=
  frameMode (plainMode e) (encodeUuidAt e 0 id)

/-- Decode a standalone `@final` `PLAIN_CDR2` `UUID` envelope (`00 06` BE / `00 07` LE). -/
def decodeUuid (e : Endian) (bs : Bytes) (maxSize : Nat := defaultMaxEnvelopeBytes) :
    Except DecodeError Basics.UUID :=
  match extractFrame (plainMode e) maxSize bs with
  | .error err => .error err
  | .ok body =>
    match decodeUuidAt e 0 body with
    | .error err => .error err
    | .ok (id, _, rest) =>
      if rest.isEmpty then .ok id else .error .trailingBytes

/-- Representability predicate for `UUri` (`string<128> authority_name`, NUL-free). -/
def uriRepresentable (u : Basics.UUri) : Bool :=
  validStringForEncode 128 u.authorityName

/-- Encode `uprotocol::v1::UUri` (`string<128>; u16; u16; u8; u16`) at `relPos` using `gapFill`. -/
def encodeUriWith (gapFill : Nat → Nat → Bytes) (e : Endian) (relPos : Nat)
    (u : Basics.UUri) : Bytes :=
  let b0 := encodeStringWith gapFill e relPos u.authorityName
  let p1 := relPos + b0.length
  let b1 := emitAlignedWith gapFill p1 2 (writeWord e 2 u.typeId.val)
  let p2 := p1 + b1.length
  let b2 := emitAlignedWith gapFill p2 2 (writeWord e 2 u.instanceId.val)
  let p3 := p2 + b2.length
  let b3 := emitAlignedWith gapFill p3 1 [BitVec.ofNat 8 u.major.val]
  let p4 := p3 + b3.length
  let b4 := emitAlignedWith gapFill p4 2 (writeWord e 2 u.resourceId.val)
  b0 ++ b1 ++ b2 ++ b3 ++ b4

/-- Canonical `UUri` body encoder at `relPos`. -/
def encodeUriAt (e : Endian) (relPos : Nat) (u : Basics.UUri) : Bytes :=
  encodeUriWith zeroGap e relPos u

/-- Decode `uprotocol::v1::UUri` starting at `relPos`. -/
def decodeUriAt (e : Endian) (relPos : Nat) (rem : Bytes) :
    Except DecodeError (Basics.UUri × Nat × Bytes) :=
  match decodeStringAt e relPos 128 rem with
  | .error err => .error err
  | .ok (auth, p1, r1) =>
    match takeAligned p1 2 2 r1 with
    | .error err => .error err
    | .ok (bType, p2, r2) =>
      match takeAligned p2 2 2 r2 with
      | .error err => .error err
      | .ok (bInst, p3, r3) =>
        match takeAligned p3 1 1 r3 with
        | .error err => .error err
        | .ok (bMaj, p4, r4) =>
          match takeAligned p4 2 2 r4 with
          | .error err => .error err
          | .ok (bRes, p5, r5) =>
            match Basics.UUri.fromFields? auth (readWord e bType) (readWord e bInst)
                (readWord e bMaj) (readWord e bRes) with
            | some u => .ok (u, p5, r5)
            | none => .error .lengthMismatch

/-- Checked encoder for a standalone `@final` `PLAIN_CDR2` `UUri` envelope. -/
def encodeUri (e : Endian) (u : Basics.UUri) : Option Bytes :=
  if uriRepresentable u then some (frameMode (plainMode e) (encodeUriAt e 0 u)) else none

/-- Decode a standalone `@final` `PLAIN_CDR2` `UUri` envelope (`00 06` BE / `00 07` LE). -/
def decodeUri (e : Endian) (bs : Bytes) (maxSize : Nat := defaultMaxEnvelopeBytes) :
    Except DecodeError Basics.UUri :=
  match extractFrame (plainMode e) maxSize bs with
  | .error err => .error err
  | .ok body =>
    match decodeUriAt e 0 body with
    | .error err => .error err
    | .ok (u, _, rest) =>
      if rest.isEmpty then .ok u else .error .trailingBytes

/-- Decode a standalone `UUri` envelope and enforce `UPProtocol.Basics.UUri.wellFormed`. -/
def decodeCheckedUri (e : Endian) (bs : Bytes) (maxSize : Nat := defaultMaxEnvelopeBytes) :
    Option Basics.UUri :=
  (decodeUri e bs maxSize).toOption.filter Basics.UUri.wellFormed

/-- Wire-neutral `UAttributes` record matching the 12 OMG IDL4 fields in declaration order. -/
structure DecodedAttributes where
  /-- Field 1: optional message `UUID`. -/
  id : Option Basics.UUID := none
  /-- Field 2: open signed 32-bit `UMessageType`. -/
  kind : Int32 := 0
  /-- Field 3: optional source `UUri`. -/
  source : Option Basics.UUri := none
  /-- Field 4: optional sink `UUri`. -/
  sink : Option Basics.UUri := none
  /-- Field 5: open signed 32-bit `UPriority`. -/
  priority : Int32 := 0
  /-- Field 6: unsigned 32-bit `ttl`. -/
  ttl : Basics.Scalar32 := 0
  /-- Field 7: optional unsigned 32-bit `permission_level`. -/
  permissionLevel : Option Basics.Scalar32 := none
  /-- Field 8: optional open signed 32-bit `commstatus`. -/
  commstatus : Option Int32 := none
  /-- Field 9: optional correlation `UUID` (`reqid`). -/
  requestId : Option Basics.UUID := none
  /-- Field 10: optional UTF-8 `token`. -/
  token : Option String := none
  /-- Field 11: optional UTF-8 `traceparent`. -/
  traceparent : Option String := none
  /-- Field 12: optional 16-bit `payload_format`. -/
  encoding : Option Basics.Id16 := none
  deriving DecidableEq, BEq, Repr

/-- Lossless bridge from XCDR2 `DecodedAttributes` to wire-agnostic `UPProtocol.Basics.Raw`. -/
def rawOfDecoded (a : DecodedAttributes) : Basics.Raw :=
  ⟨a.kind, a.id, a.source, a.sink, a.priority, a.ttl, a.permissionLevel, a.token, a.requestId,
    a.commstatus, a.traceparent, a.encoding.map fun enc => [Fin.ofNat (2 ^ 32) enc.val]⟩

/-- Convert typed `UPProtocol.Basics.UAttributes` to `DecodedAttributes` for XCDR2 encoding. -/
def toDecoded (a : Basics.UAttributes) : DecodedAttributes :=
  ⟨a.id, (Basics.descriptor a.kind).1, a.source, a.sink, a.priority, a.ttl, a.permissionLevel,
    a.commstatus, a.requestId, a.token, a.traceparent, a.encoding⟩

/-- Representability predicate for `DecodedAttributes` string lengths and NUL-freeness. -/
def attributesRepresentable (maxStrBytes : Nat) (a : DecodedAttributes) : Bool :=
  a.source.all uriRepresentable &&
  a.sink.all uriRepresentable &&
  a.token.all (validStringForEncode maxStrBytes) &&
  a.traceparent.all (validStringForEncode maxStrBytes)

/-- Encode `uprotocol::v1::UAttributes` (fields 1..12 in OMG IDL4 order) using `gapFill`. -/
def encodeAttributesWith (gapFill : Nat → Nat → Bytes) (e : Endian) (relPos : Nat)
    (a : DecodedAttributes) : Bytes :=
  let b1 := encodeOptAt relPos a.id (encodeUuidWith gapFill e)
  let p2 := relPos + b1.length
  let b2 := emitAlignedWith gapFill p2 4 (writeI32 e a.kind)
  let p3 := p2 + b2.length
  let b3 := encodeOptAt p3 a.source (encodeUriWith gapFill e)
  let p4 := p3 + b3.length
  let b4 := encodeOptAt p4 a.sink (encodeUriWith gapFill e)
  let p5 := p4 + b4.length
  let b5 := emitAlignedWith gapFill p5 4 (writeI32 e a.priority)
  let p6 := p5 + b5.length
  let b6 := emitAlignedWith gapFill p6 4 (writeWord e 4 a.ttl.val)
  let p7 := p6 + b6.length
  let b7 := encodeOptAt p7 a.permissionLevel (fun p n =>
    emitAlignedWith gapFill p 4 (writeWord e 4 n.val))
  let p8 := p7 + b7.length
  let b8 := encodeOptAt p8 a.commstatus (fun p c => emitAlignedWith gapFill p 4 (writeI32 e c))
  let p9 := p8 + b8.length
  let b9 := encodeOptAt p9 a.requestId (encodeUuidWith gapFill e)
  let p10 := p9 + b9.length
  let b10 := encodeOptAt p10 a.token (encodeStringWith gapFill e)
  let p11 := p10 + b10.length
  let b11 := encodeOptAt p11 a.traceparent (encodeStringWith gapFill e)
  let p12 := p11 + b11.length
  let b12 := encodeOptAt p12 a.encoding (fun p enc =>
    emitAlignedWith gapFill p 2 (writeWord e 2 enc.val))
  b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12

/-- Canonical `UAttributes` body encoder at `relPos`. -/
def encodeAttributesAt (e : Endian) (relPos : Nat) (a : DecodedAttributes) : Bytes :=
  encodeAttributesWith zeroGap e relPos a

/-- Decode `uprotocol::v1::UAttributes` fields 1..12 starting at `relPos`. -/
def decodeAttributesAt (e : Endian) (relPos maxStrBytes : Nat) (rem : Bytes) :
    Except DecodeError (DecodedAttributes × Nat × Bytes) :=
  match decodeOptAt relPos rem (decodeUuidAt e) with
  | .error err => .error err
  | .ok (id, p2, r2) =>
    match takeAligned p2 4 4 r2 with
    | .error err => .error err
    | .ok (bKind, p3, r3) =>
      match decodeOptAt p3 r3 (decodeUriAt e) with
      | .error err => .error err
      | .ok (src, p4, r4) =>
        match decodeOptAt p4 r4 (decodeUriAt e) with
        | .error err => .error err
        | .ok (dst, p5, r5) =>
          match takeAligned p5 4 4 r5 with
          | .error err => .error err
          | .ok (bPrio, p6, r6) =>
            match takeAligned p6 4 4 r6 with
            | .error err => .error err
            | .ok (bTtl, p7, r7) =>
              match decodeOptAt p7 r7 (fun p bs =>
                  match takeAligned p 4 4 bs with
                  | .error err => .error err
                  | .ok (bw, p', r') => .ok (Fin.ofNat (2 ^ 32) (readWord e bw), p', r')) with
              | .error err => .error err
              | .ok (perm, p8, r8) =>
                match decodeOptAt p8 r8 (fun p bs =>
                    match takeAligned p 4 4 bs with
                    | .error err => .error err
                    | .ok (bw, p', r') => .ok (readI32 e bw, p', r')) with
                | .error err => .error err
                | .ok (comm, p9, r9) =>
                  match decodeOptAt p9 r9 (decodeUuidAt e) with
                  | .error err => .error err
                  | .ok (reqid, p10, r10) =>
                    match decodeOptAt p10 r10 (fun p bs => decodeStringAt e p maxStrBytes bs) with
                    | .error err => .error err
                    | .ok (tok, p11, r11) =>
                      match decodeOptAt p11 r11
                          (fun p bs => decodeStringAt e p maxStrBytes bs) with
                      | .error err => .error err
                      | .ok (tr, p12, r12) =>
                        match decodeOptAt p12 r12 (fun p bs =>
                            match takeAligned p 2 2 bs with
                            | .error err => .error err
                            | .ok (bw, p', r') =>
                              .ok (Fin.ofNat 65536 (readWord e bw), p', r')) with
                        | .error err => .error err
                        | .ok (enc, p13, r13) =>
                          .ok (⟨id, readI32 e bKind, src, dst, readI32 e bPrio,
                            Fin.ofNat (2 ^ 32) (readWord e bTtl), perm, comm, reqid, tok, tr,
                            enc⟩, p13, r13)

/-- Checked encoder for a standalone `@final` `PLAIN_CDR2` `UAttributes` envelope. -/
def encodeAttributes (e : Endian) (a : DecodedAttributes)
    (maxStrBytes : Nat := defaultMaxStringBytes)
    (maxSize : Nat := defaultMaxEnvelopeBytes) : Option Bytes :=
  if attributesRepresentable maxStrBytes a then
    let frame := frameMode (plainMode e) (encodeAttributesAt e 0 a)
    if frame.length ≤ maxSize then some frame else none
  else none

/-- Decode a standalone `@final` `PLAIN_CDR2` `UAttributes` envelope (`00 06` BE / `00 07` LE). -/
def decodeAttributes (e : Endian) (bs : Bytes)
    (maxStrBytes : Nat := defaultMaxStringBytes)
    (maxSize : Nat := defaultMaxEnvelopeBytes) : Except DecodeError DecodedAttributes :=
  match extractFrame (plainMode e) maxSize bs with
  | .error err => .error err
  | .ok body =>
    match decodeAttributesAt e 0 maxStrBytes body with
    | .error err => .error err
    | .ok (a, _, rest) =>
      if rest.isEmpty then .ok a else .error .trailingBytes

/-- Decode a `UAttributes` envelope, convert via `UPProtocol.Basics.decode?`, and enforce
`UPProtocol.Basics.valid` (including authority and traceparent validation). -/
def decodeCheckedAttributes (e : Endian) (bs : Bytes) (hasPayload : Bool)
    (maxStrBytes : Nat := defaultMaxStringBytes)
    (maxSize : Nat := defaultMaxEnvelopeBytes) : Option Basics.UAttributes :=
  (decodeAttributes e bs maxStrBytes maxSize).toOption.bind fun d =>
    (Basics.decode? (rawOfDecoded d)).filter (Basics.valid · hasPayload)

/-! ## Distinct per-endian envelope identifiers and payload encoding negotiation -/

/-- Interop grammar version tag, disjoint from sealed closed-reader XCDR2 v2. -/
def interopVersion : Nat := 3

/-- Grammar tag for `@final` `PLAIN_CDR2` BE `UUID` envelopes. -/
def grammarUuidBe : Nat := 10

/-- Grammar tag for `@final` `PLAIN_CDR2` LE `UUID` envelopes. -/
def grammarUuidLe : Nat := 11

/-- Grammar tag for `@final` `PLAIN_CDR2` BE `UUri` envelopes. -/
def grammarUriBe : Nat := 12

/-- Grammar tag for `@final` `PLAIN_CDR2` LE `UUri` envelopes. -/
def grammarUriLe : Nat := 13

/-- Grammar tag for `@final` `PLAIN_CDR2` BE `UAttributes` envelopes. -/
def grammarAttributesBe : Nat := 14

/-- Grammar tag for `@final` `PLAIN_CDR2` LE `UAttributes` envelopes. -/
def grammarAttributesLe : Nat := 15

/-- Distinct grammar tag for each of the four interoperable XCDR2 payload modes. -/
def grammarPayload : Xcdr2Mode → Nat
  | .plainFinalBe => 16
  | .plainFinalLe => 17
  | .delimitedAppendableBe => 18
  | .delimitedAppendableLe => 19

/-- Deployment-assigned private-use wire format identifiers for all six metadata envelopes. -/
structure EnvelopeIds where
  /-- Private-use ID for `UUID` in `CDR2_BE` (`00 06`). -/
  uuidBe : Nat
  /-- Private-use ID for `UUID` in `CDR2_LE` (`00 07`). -/
  uuidLe : Nat
  /-- Private-use ID for `UUri` in `CDR2_BE` (`00 06`). -/
  uriBe : Nat
  /-- Private-use ID for `UUri` in `CDR2_LE` (`00 07`). -/
  uriLe : Nat
  /-- Private-use ID for `UAttributes` in `CDR2_BE` (`00 06`). -/
  attributesBe : Nat
  /-- Private-use ID for `UAttributes` in `CDR2_LE` (`00 07`). -/
  attributesLe : Nat
  deriving DecidableEq, Repr

/-- Ordered list of all six envelope identifiers for uniqueness and range checks. -/
def EnvelopeIds.toList (ids : EnvelopeIds) : List Nat :=
  [ids.uuidBe, ids.uuidLe, ids.uriBe, ids.uriLe, ids.attributesBe, ids.attributesLe]

/-- Six distinct `Rpc.Grammar` bindings for the per-endian metadata envelopes. -/
def EnvelopeIds.grammars (ids : EnvelopeIds) : List Rpc.Grammar :=
  [⟨ids.uuidBe, grammarUuidBe, interopVersion⟩,
   ⟨ids.uuidLe, grammarUuidLe, interopVersion⟩,
   ⟨ids.uriBe, grammarUriBe, interopVersion⟩,
   ⟨ids.uriLe, grammarUriLe, interopVersion⟩,
   ⟨ids.attributesBe, grammarAttributesBe, interopVersion⟩,
   ⟨ids.attributesLe, grammarAttributesLe, interopVersion⟩]

/-- Validate that all six envelope identifiers are private-use (`0xF000..0xFFFE`),
pairwise distinct, and mutually exclusive with every native, outer, sealed, and payload
binding in the governing deployment. -/
def interopDeploymentValid (dep : Rpc.Deployment) (extra : List Rpc.Grammar)
    (ids : EnvelopeIds) : Bool :=
  dep.valid &&
  ids.toList.all Rpc.isPrivateId &&
  decide ids.toList.Nodup &&
  Rpc.privateGrammarsConsistent dep (extra ++ ids.grammars)

/-- Separate payload `EncodingId` negotiation: accepts `0` (`contract`) only when
`contractAgreed = true` or any private-use ID `0xF000..0xFFFE`, and unconditionally rejects
JSON (`3`), all other registry IDs, reserved IDs, and out-of-range IDs. -/
def payloadEncodingValid (id : Nat) (contractAgreed : Bool) : Bool :=
  match Rpc.idClass id with
  | .contract => contractAgreed
  | .privateUse => true
  | .registry | .reserved | .outOfRange => false

/-- Deployment-checked payload `EncodingId` negotiation binding private-use IDs to the exact
interoperable XCDR2 mode grammar in the governing deployment. -/
def payloadEncodingAgreed (dep : Rpc.Deployment) (extra : List Rpc.Grammar)
    (mode : Xcdr2Mode) (id : Nat) (contractAgreed : Bool) : Bool :=
  match Rpc.idClass id with
  | .contract => contractAgreed
  | .privateUse =>
    dep.valid &&
    decide (⟨id, grammarPayload mode, interopVersion⟩ ∈
      Rpc.deploymentGrammars dep ++ extra) &&
    Rpc.privateGrammarsConsistent dep extra
  | .registry | .reserved | .outOfRange => false

/-! ## Interoperable payload engine (closed-writer and bounded open-suffix evolution) -/

/-- Evolution policy for `@appendable` `D_CDR2` (`00 08`/`00 09`) payload endpoints. -/
inductive EvolutionPolicy where
  /-- Exact declared writer set (`reader :: alternatives`), zero unknown-suffix skip. -/
  | closedDeclared
  /-- OMG `@appendable` evolution with an explicit byte cap on skipped unknown trailing octets. -/
  | boundedOpenSuffix (maxSkipBytes : Nat)
  deriving DecidableEq, Repr

/-- Interoperable XCDR2 payload endpoint configured before inspecting input octets. -/
structure InteropEndpoint where
  /-- Receiving schema. -/
  reader : XCDR2.Schema
  /-- Additional declared writer schemas (empty for `@final` `PLAIN_CDR2`). -/
  alternatives : List XCDR2.Schema := []
  /-- Local maximum frame extent in octets. -/
  maxSize : Nat
  /-- Fixed OMG XCDR2 representation mode. -/
  mode : Xcdr2Mode := .delimitedAppendableLe
  /-- Evolution policy (`closedDeclared` required for `plainFinal*`). -/
  evolution : EvolutionPolicy := .closedDeclared
  /-- Effective member-count cap (clamped to the global ceiling `268,402,688`). -/
  memberCap : Nat := 268402688
  /-- Optional target extent arithmetic ceiling (e.g., `2^31 - 1` on 32-bit targets). -/
  targetExtentLimit : Option Nat := none
  deriving Repr

/-- Lift a sealed `XCDR2.Endpoint` to its exact interoperable counterpart
(`delimitedAppendableLe` + `closedDeclared`). -/
def fromSealed (e : XCDR2.Endpoint) : InteropEndpoint :=
  { reader := e.reader
    alternatives := e.alternatives
    maxSize := e.maxSize
    mode := .delimitedAppendableLe
    evolution := .closedDeclared
    memberCap := 268402688
    targetExtentLimit := none }

/-- ASCII lowercase conversion for one character. -/
def asciiLowerChar (c : Char) : Char :=
  if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

/-- ASCII lowercase conversion for case-insensitive IDL4 label comparison. -/
def asciiLower (s : String) : String :=
  String.ofList (s.toList.map asciiLowerChar)

/-- ASCII alphabetic character check (`[A-Za-z]`). -/
def isAsciiAlpha (c : Char) : Bool :=
  ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z')

/-- ASCII OMG IDL4 identifier continuation character (`[A-Za-z0-9_]`). -/
def isAsciiIdCont (c : Char) : Bool :=
  isAsciiAlpha c || ('0' ≤ c && c ≤ '9') || c == '_'

/-- OMG IDL4 identifier syntax: non-empty ASCII `[A-Za-z][A-Za-z0-9_]*` with zero NULs. -/
def validIdlLabel (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => isAsciiAlpha c && cs.all isAsciiIdCont

/-- Declared writer schemas (`reader :: alternatives`). -/
def interopWriters (e : InteropEndpoint) : List XCDR2.Schema :=
  e.reader :: e.alternatives

/-- Body length of `s` starting at `mode`'s byte-4-relative body origin. -/
def bodyLengthMode (mode : Xcdr2Mode) (s : XCDR2.Schema) : Nat :=
  XCDR2.bodyLength mode.bodyOrigin s

/-- Complete frame extent of schema `s` under `mode`. -/
def extentMode (mode : Xcdr2Mode) (s : XCDR2.Schema) : Nat :=
  extentForBody mode (bodyLengthMode mode s)

/-- Largest declared writer body length on endpoint `e`. -/
def maxDeclaredBody (e : InteropEndpoint) : Nat :=
  ((interopWriters e).map (bodyLengthMode e.mode)).foldl max 0

/-- Explicit maximum admitted input frame extent for endpoint `e`. -/
def interopMaxInput (e : InteropEndpoint) : Nat :=
  match e.mode.isDelimited, e.evolution with
  | false, _ => extentMode e.mode e.reader
  | true, .closedDeclared =>
    ((interopWriters e).map (extentMode e.mode)).foldl max 0
  | true, .boundedOpenSuffix maxSkip =>
    let maxBody := max (maxDeclaredBody e) (bodyLengthMode e.mode e.reader + maxSkip)
    extentForBody e.mode maxBody

/-- Reject distinct declared writer signatures sharing the same body length. -/
def interopUnambiguous (e : InteropEndpoint) : Bool :=
  (interopWriters e).all fun s => (interopWriters e).all fun t =>
    decide (bodyLengthMode e.mode s = bodyLengthMode e.mode t →
      XCDR2.signature s = XCDR2.signature t)

/-- Effective member-count cap clamped to the global XCDR2 limit `268,402,688`. -/
def effectiveMemberCap (cap : Nat) : Nat := min cap 268402688

/-- Full IDL4 schema setup validation with explicit error precedence:
`emptyDimension` and `bodyTooLarge` are checked BEFORE `invalidDefault`. -/
def validateSchema (mode : Xcdr2Mode) (maxSize : Nat) (s : XCDR2.Schema)
    (memberCap : Nat := 268402688) (targetLimit : Option Nat := none) :
    Except SetupError Unit :=
  if s.length > effectiveMemberCap memberCap then .error .memberCapExceeded
  else if !s.all (fun f => validIdlLabel f.name) then .error .invalidLabel
  else if !(s.map fun f => asciiLower f.name).Nodup then .error .duplicateLabel
  else if !s.all (fun f => f.dimensions.all (fun d => decide (0 < d))) then
    .error .emptyDimension
  else
    let n := bodyLengthMode mode s
    if n ≥ 256 ^ 4 then .error .bodyTooLarge
    else
      let ext := extentForBody mode n
      if targetLimit.any (fun lim => decide (ext > lim)) then .error .extentExceedsTarget
      else if ext > maxSize then .error .extentExceedsMaxSize
      else if !s.all (fun f =>
          match f.defaultBits with
          | none => true
          | some bs => XCDR2.validBits f bs) then .error .invalidDefault
      else .ok ()

/-- Structural schema readiness predicate (independent of IDL4 label syntax) used to keep
closed-reader refinement exact on every sealed `XCDR2.Endpoint`. -/
def coreSchemaValid (mode : Xcdr2Mode) (maxSize memberCap : Nat)
    (targetLimit : Option Nat) (s : XCDR2.Schema) : Bool :=
  decide (s.length ≤ effectiveMemberCap memberCap) &&
  let n := bodyLengthMode mode s
  let ext := extentForBody mode n
  decide ((s.map XCDR2.Field.name).Nodup ∧ n < 256 ^ 4 ∧ ext ≤ maxSize) &&
  targetLimit.all (fun lim => decide (ext ≤ lim)) &&
  s.all fun f => f.dimensions.all (fun d => decide (0 < d)) &&
    match f.defaultBits with
    | none => true
    | some bs => XCDR2.validBits f bs

/-- Structural endpoint readiness predicate enforced by `decodePayload`. -/
def coreEndpointReady (e : InteropEndpoint) : Bool :=
  (e.mode.isDelimited || (e.alternatives.isEmpty && e.evolution == .closedDeclared)) &&
  (interopWriters e).all (fun w =>
    coreSchemaValid e.mode e.maxSize e.memberCap e.targetExtentLimit w &&
    XCDR2.compatible e.reader w) &&
  interopUnambiguous e &&
  (match e.mode.isDelimited, e.evolution with
   | true, .boundedOpenSuffix maxSkip =>
     let maxBody := max (maxDeclaredBody e) (bodyLengthMode e.mode e.reader + maxSkip)
     let inMax := extentForBody e.mode maxBody
     decide (maxBody < 256 ^ 4 ∧ inMax ≤ e.maxSize) &&
     e.targetExtentLimit.all (fun lim => decide (inMax ≤ lim))
   | _, _ => true)

/-- Recursively validate every declared writer schema and its compatibility with `e.reader`. -/
def validateWriters (e : InteropEndpoint) : List XCDR2.Schema → Except SetupError Unit
  | [] => .ok ()
  | w :: ws =>
    match validateSchema e.mode e.maxSize w e.memberCap e.targetExtentLimit with
    | .error err => .error err
    | .ok () =>
      if !XCDR2.compatible e.reader w then .error .incompatibleWriter
      else validateWriters e ws

/-- Full endpoint setup check returning explicit `SetupError` causes. -/
def validateEndpoint (e : InteropEndpoint) : Except SetupError Unit :=
  if !e.mode.isDelimited && (!e.alternatives.isEmpty || e.evolution ≠ .closedDeclared) then
    .error .finalModeDisallowsEvolution
  else match validateWriters e (interopWriters e) with
    | .error err => .error err
    | .ok () =>
      if !interopUnambiguous e then .error .ambiguousWriterLength
      else match e.mode.isDelimited, e.evolution with
        | true, .boundedOpenSuffix maxSkip =>
          let maxBody := max (maxDeclaredBody e) (bodyLengthMode e.mode e.reader + maxSkip)
          if maxBody ≥ 256 ^ 4 then .error .bodyTooLarge
          else
            let inMax := extentForBody e.mode maxBody
            if e.targetExtentLimit.any (fun lim => decide (inMax > lim)) then
              .error .extentExceedsTarget
            else if inMax > e.maxSize then .error .extentExceedsMaxSize
            else .ok ()
        | _, _ => .ok ()

/-- Materialize `r` from writer `w` at alignment origin `p`, defaulting omitted trailing fields. -/
def materializeAt (p : Nat) (r w : XCDR2.Schema) (body : Bytes) : XCDR2.Value :=
  XCDR2.extract p r.length w body ++ (r.drop w.length).map XCDR2.fallback

/-- Split reader schema `r` into `(presentPrefix, omittedSuffix)` against a shorter body,
refusing mid-gap/mid-field truncation (`.partialMember`) and omitted mandatory fields
(`.missingMandatoryField`). -/
def splitPrefix (p : Nat) : XCDR2.Schema → Bytes →
    Except DecodeError (XCDR2.Schema × XCDR2.Schema)
  | [], [] => .ok ([], [])
  | [], _ :: _ => .error .trailingBytes
  | f :: fs, [] =>
    if (f :: fs).all (!·.mandatory) then .ok ([], f :: fs)
    else .error .missingMandatoryField
  | f :: fs, rem =>
    let step := XCDR2.gap p f + XCDR2.size f
    if rem.length < step then .error .partialMember
    else match splitPrefix (p + step) fs (rem.drop step) with
      | .error err => .error err
      | .ok (pre, suf) => .ok (f :: pre, suf)

/-- Checked encoder for an interoperable XCDR2 payload in any of the four modes. -/
def encodePayload (mode : Xcdr2Mode) (maxSize : Nat) (s : XCDR2.Schema) (v : XCDR2.Value)
    (memberCap : Nat := 268402688) (targetLimit : Option Nat := none) : Option Bytes :=
  if (validateSchema mode maxSize s memberCap targetLimit).isOk && XCDR2.wellFormed s v then
    some (frameMode mode (XCDR2.pack mode.bodyOrigin s v))
  else none

/-- Endian-parameterized row-major flattening of a typed scalar or multi-dimensional array. -/
def flattenMode (e : Endian) {k : XCDR2.Primitive} {ds : List Nat}
    (a : XCDR2.Index ds → XCDR2.Scalar k) : Bytes :=
  match ds with
  | [] => writeWord e (XCDR2.width k) (a .scalar).bits.toNat
  | n :: rest =>
    (List.finRange n).flatMap fun i => flattenMode e (ds := rest) (fun tail => a (.axis i tail))

/-- Encode typed language declarations in mode `mode`. -/
def encodeMembersMode (mode : Xcdr2Mode) (maxSize : Nat) (members : List XCDR2.Member)
    (memberCap : Nat := 268402688) (targetLimit : Option Nat := none) : Option Bytes :=
  encodePayload mode maxSize (members.map XCDR2.Member.field)
    (members.map fun m => flattenMode mode.endian m.value) memberCap targetLimit

/-- Decode an interoperable XCDR2 payload frame under endpoint `e`'s fixed mode and evolution
policy, validating all Booleans before materializing any value or default. -/
def decodePayload (e : InteropEndpoint) (bs : Bytes) : Except DecodeError XCDR2.Value :=
  match extractFrame e.mode e.maxSize bs with
  | .error err => .error err
  | .ok body =>
    if !coreEndpointReady e then .error .unadmittedWriter
    else if !e.mode.isDelimited then
      let expected := bodyLengthMode e.mode e.reader
      if body.length < expected then .error .truncated
      else if body.length > expected then .error .trailingBytes
      else if !XCDR2.scan 0 e.reader body then .error .invalidBoolean
      else .ok (XCDR2.extract 0 e.reader.length e.reader body)
    else
      match e.evolution with
      | .closedDeclared =>
        match (interopWriters e).find? (fun w => decide (XCDR2.bodyLength 4 w = body.length)) with
        | none => .error .unadmittedWriter
        | some w =>
          if !XCDR2.scan 4 w body then .error .invalidBoolean
          else .ok (materializeAt 4 e.reader w body)
      | .boundedOpenSuffix maxSkip =>
        let readerLen := XCDR2.bodyLength 4 e.reader
        if body.length = readerLen then
          if !XCDR2.scan 4 e.reader body then .error .invalidBoolean
          else .ok (XCDR2.extract 4 e.reader.length e.reader body)
        else if body.length < readerLen then
          if body.isEmpty then .error .unadmittedWriter
          else match splitPrefix 4 e.reader body with
            | .error err => .error err
            | .ok (pre, suf) =>
              if !XCDR2.scan 4 pre body then .error .invalidBoolean
              else .ok (XCDR2.extract 4 pre.length pre body ++ suf.map XCDR2.fallback)
        else
          if e.reader.isEmpty then .error .unadmittedWriter
          else match e.alternatives.find?
              (fun w => decide (XCDR2.bodyLength 4 w = body.length)) with
            | some w =>
              if !XCDR2.scan 4 w body then .error .invalidBoolean
              else .ok (XCDR2.extract 4 e.reader.length w body)
            | none =>
              if body.length - readerLen > maxSkip then .error .unknownSuffixTooLong
              else if !XCDR2.scan 4 e.reader body then .error .invalidBoolean
              else .ok (XCDR2.extract 4 e.reader.length e.reader body)

/-- Decode an interoperable XCDR2 payload and enforce a declared allocation boundary after
all wire checks succeed. -/
def readInteropPayload (e : InteropEndpoint) (bs : Bytes) (allocationAvailable : Bool) :
    Except DecodeError XCDR2.Value :=
  match decodePayload e bs with
  | .error err => .error err
  | .ok v => if allocationAvailable then .ok v else .error .allocationFailed

/-- Bridge an interoperable XCDR2 payload endpoint into `UPProtocol.Wires.Serialized.Contract`,
carrying reader output extent (`maximum`) and maximum admitted input extent (`maxInput`)
independently without modifying the sealed closed-reader contract. -/
def interopPayloadContract (e : InteropEndpoint) (id : Nat) (writeAlloc readAlloc : Bool) :
    Serialized.Contract XCDR2.Value :=
  let outSize := extentMode e.mode e.reader
  let inMax := interopMaxInput e
  let g := grammarPayload e.mode
  { valid := (validateEndpoint e).isOk && Rpc.isPrivateId id
    encoding := id
    minimum := outSize
    maximum := some outSize
    encode := fun v => encodePayload e.mode e.maxSize e.reader v e.memberCap e.targetExtentLimit
    decode := fun bs => (decodePayload e bs).toOption
    allocateWrite := writeAlloc
    allocateRead := readAlloc
    maxInput := some inMax
    grammar := g
    version := interopVersion
    binding := ⟨id, g, interopVersion⟩ }

end UPProtocol.Wires.XcdrInterop
