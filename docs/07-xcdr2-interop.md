<!-- SPDX-License-Identifier: Apache-2.0 -->
# Interoperable OMG XCDR2 Wire Format

This chapter documents the additive OMG DDS-XTypes 1.3 interoperable XCDR2 specification in
[XcdrInterop.lean](../UPProtocol/Spec/Wires/XcdrInterop.lean), its proofs in
[Thm/Wires/XcdrInterop.lean](../UPProtocol/Thm/Wires/XcdrInterop.lean), and its executable vector
suite in [Examples/Wires/XcdrInterop.lean](../UPProtocol/Examples/Wires/XcdrInterop.lean).

The sealed little-endian appendable closed-reader model in
[Xcdr.lean](../UPProtocol/Spec/Wires/Xcdr.lean) remains byte-for-byte intact and is refined
without modification (`sealed_closed_reader_refinement`).

## Representation Matrix and Encapsulation Header

Every XCDR2 frame begins with a 4-byte encapsulation header `[idHi, idLo, opt0, opt1]`, where
bytes `0..1` are always big-endian (OMG DDS-XTypes 1.3 §7.6.3.1.2 Table 60). The expected
`Xcdr2Mode` is fixed at endpoint setup before inspecting wire bytes
(`req~wire-xcdr2-no-byte-choice~1`).

| `Xcdr2Mode` | Bytes `0..1` | OMG Name | Byte Order | `DHEADER` (`4..7`) | Body Origin | Status |
|---|---|---|---|---|---|---|
| `plainFinalBe` | `00 06` | `CDR2_BE` (`PLAIN_CDR2`) | Big-Endian | None | Byte `4` (`relPos = 0`) | Authorized |
| `plainFinalLe` | `00 07` | `CDR2_LE` (`PLAIN_CDR2`) | Little-Endian | None | Byte `4` (`relPos = 0`) | Authorized |
| `delimitedAppendableBe` | `00 08` | `D_CDR2_BE` (`D_CDR2`) | Big-Endian | 4 B BE `u32` | Byte `8` (`relPos = 4`) | Authorized |
| `delimitedAppendableLe` | `00 09` | `D_CDR2_LE` (`D_CDR2`) | Little-Endian | 4 B LE `u32` | Byte `8` (`relPos = 4`) | Authorized |
| *(refused)* | `00 0A` | `PL_CDR2_BE` (`@mutable`) | — | — | — | `.unsupportedMutablePlCdr2` |
| *(refused)* | `00 0B` | `PL_CDR2_LE` (`@mutable`) | — | — | — | `.unsupportedMutablePlCdr2` |
| *(refused)* | `06 00`, other | Swapped / unknown | — | — | — | `.encapsulationMismatch` |

Deterministic decode error precedence (`extractFrame`):

1. `bs.length < 4` returns `.truncated`.
2. `bs.take 2 ∈ {[0, 0x0A], [0, 0x0B]}` returns `.unsupportedMutablePlCdr2`
   (`mutable_be_refused`, `mutable_le_refused`).
3. `bs.take 2 ≠ mode.encapId` returns `.encapsulationMismatch`
   (`swapped_fixed_layout_refused`, `mode_encap_disjoint`).
4. For delimited modes (`00 08`/`00 09`), `bs.length < 8` returns `.truncated`.
5. Exact length, 4-byte frame alignment, and `maxSize` checks follow with zero overread
   (`extractFrame_sound`, `interop_no_overread`).

## Alignment Origin, Padding, and NUL-Counted UTF-8 Strings

- **Byte-4 alignment origin:** Relative alignment positions (`relPos`) are measured from byte `4`
  (immediately after the encapsulation header). `PLAIN_CDR2` starts at `relPos = 0`; `D_CDR2`
  places its 4-byte `DHEADER` at `relPos = 0..4` and starts the body at `relPos = 4`.
- **Max 4-byte alignment (DDS-XTypes 1.3 Table 37):** `alignOf w := min 4 w`. 64-bit scalars
  (`i64`, `u64`, `f64`) align strictly to 4 octets, never 8 (`alignment_max_four`), and shifting
  `relPos` by 4 preserves all primitive alignment gaps (`align_origin_mod4_equiv`).
- **Padding semantics:** Encoders zero-initialize internal alignment gaps and 0..3 trailing EOF
  pad octets, emitting alignment padding only immediately before the next member that requires it.
  Decoders accept arbitrary octets in internal gaps, trailing EOF pad, `opt0`, and `opt1 & 0xFC`
  (`payload_padding_irrelevant`, `envelope_padding_irrelevant`).
- **NUL-counted UTF-8 strings (DDS-XTypes 1.3 §7.4.1.1.5 / §7.4.3.5.3 Rule 3):** Strings align to
  4, write a `u32` byte count `n = utf8.length + 1`, and emit UTF-8 bytes followed by one `0x00`
  terminator (`""` encodes as `n = 1` + `[0x00]`). Decoders reject `n = 0`
  (`.invalidStringZeroLength`), short input (`.truncated`), missing trailing `0x00`
  (`.invalidStringMissingNul`), interior `0x00` (`.invalidStringInteriorNul`), lengths exceeding
  `maxBytes` (`.stringTooLong`), and invalid UTF-8 (`.invalidStringUtf8`).

## Canonical OMG IDL4 Metadata Envelopes

Metadata envelopes use `@final` `PLAIN_CDR2` (`00 06` BE / `00 07` LE) with inline 1-byte
`is_present ∈ {0x00, 0x01}` per `@optional` member (DDS-XTypes 1.3 §7.4.3.5.3 Rule 16). Absent
optional members emit only `0x00` with no trailing alignment; any octet outside `{0x00, 0x01}`
fails with `.invalidBoolean` (`attributes_invalid_optional_bool_refused`).

```idl
module uprotocol {
  module v1 {
    @final struct UUID {
      uint64 msb;
      uint64 lsb;
    };

    @final struct UUri {
      string<128> authority_name;
      uint16 ue_type_id;
      uint16 ue_instance_id;
      uint8  ue_version_major;
      uint16 resource_id;
    };

    @final struct UAttributes {
      @optional UUID   id;               // field 1
      int32            type;             // field 2 (open signed enum)
      @optional UUri   source;           // field 3
      @optional UUri   sink;             // field 4
      int32            priority;         // field 5 (open signed enum)
      uint32           ttl;              // field 6
      @optional uint32 permission_level; // field 7
      @optional int32  commstatus;       // field 8 (open signed enum)
      @optional UUID   reqid;            // field 9
      @optional string token;            // field 10
      @optional string traceparent;      // field 11
      @optional uint16 payload_format;   // field 12 (Id16, < 65536)
    };
  };
};
```

`rawOfDecoded`, `toDecoded`, `decodeCheckedUri`, and `decodeCheckedAttributes` bridge decoded
envelopes losslessly into wire-agnostic `UPProtocol.Basics` validation (`attributes_raw_bridge`).

## Identifiers and Payload Encoding Negotiation

- **Six pairwise-distinct envelope identifiers (`EnvelopeIds`):** `uuidBe`, `uuidLe`, `uriBe`,
  `uriLe`, `attributesBe`, and `attributesLe` must each lie in private-use range `0xF000..0xFFFE`,
  remain pairwise distinct, and avoid collisions with native, outer E2E, sealed XCDR2, or payload
  bindings in the governing `Rpc.Deployment` (`envelope_ids_pairwise_distinct`).
- **Separate payload encoding negotiation (`payloadEncodingValid`):** Accepts `0` (`contract`)
  only when `contractAgreed = true`, or private-use `0xF000..0xFFFE`. JSON (`3`), all other
  registry IDs, reserved IDs (`0xE000..0xEFFF`, `0xFFFF`), and values `≥ 0x10000` are
  unconditionally rejected (`payload_encoding_never_json`).

## Interoperable Payload Evolution and Composition Bounds

- **`closedDeclared`:** Exact big- and little-endian generalization of sealed `XCDR2.decode`
  (`closed_evolution_sound`, `sealed_closed_reader_refinement`).
- **`boundedOpenSuffix maxSkipBytes`:** Supports OMG `@appendable` evolution with an explicit
  unknown-suffix byte ceiling:
  - Shorter writers default omitted trailing optional fields only after prefix Boolean validation
    passes (`open_suffix_trailing_omission_defaulted`), refusing omitted mandatory fields
    (`.missingMandatoryField`, `open_suffix_mandatory_omission_refused`) and mid-gap/mid-field
    truncation (`.partialMember`, `open_suffix_partial_member_refused`).
  - Longer writers first match any declared alternative (`open_suffix_declared_longer_ok`,
    validating all its Booleans even beyond `maxSkipBytes`), and otherwise skip unknown trailing
    octets up to `maxSkipBytes` (`open_suffix_within_bound_ok`), refusing `skipLen > maxSkipBytes`
    with `.unknownSuffixTooLong` (`open_suffix_over_bound_refused`).
  - Declared allocation failures after wire acceptance return `.allocationFailed`
    (`UCode.resourceExhausted`) with zero defaults (`read_interop_alloc_fail_no_default`).
- **Setup hygiene (`validateSchema` / `validateEndpoint`):** Enforces `emptyDimension` and
  `bodyTooLarge` before `invalidDefault`, parameterized `targetExtentLimit`, OMG IDL4
  `[A-Za-z][A-Za-z0-9_]*` labels with case-insensitive uniqueness, parameterized `memberCap`, and
  disallows evolution on `@final` modes.
- **`Serialized.Contract` bridge (`interopPayloadContract`):** Reports reader output extent
  (`maximum`) and `interopMaxInput` (`maxInput`) independently, proving every accepted frame fits
  within `Serialized.Composition.maxExtent` (`interop_max_input_sound`,
  `interop_all_accepted_fit_composition`).
