-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Thm.Wires.Protobuf

/-!
# Executable ground tests and concrete regressions for `UPProtocol.Thm.Wires.Protobuf`

Relocated from `UPProtocol.Thm.Wires.Protobuf` so `UPProtocol/Thm/` holds strictly symbolic parameterized theorems.
-/

namespace UPProtocol

namespace Wires

namespace Protobuf
open UPProtocol.Basics

/-- One identical byte list, with an explicitly present empty authority, decodes to two
distinct UUris under the two descriptors, so decoding success cannot select a schema
(`dsn~uri-schema-generation-no-trial~1`, basics/uri.adoc:220–222; physical presence under
cross-generation conversion is covered separately by `dsn~uri-schema-generation-no-default~3`,
basics/uri.adoc:295–298). -/
theorem descriptor_ambiguity :
    let bs : Bytes := [10, 0, 16, 1, 24, 1, 32, 1]
    uri? .current bs = some ⟨"", 1, 1, 1, 0⟩ ∧ uri? .packedAdapter bs = some ⟨"", 1, 0, 1, 1⟩ ∧
      uri? .current bs ≠ uri? .packedAdapter bs := by decide

/-- Without the authority tag the six-byte form decodes under the current descriptor but
fails the ancestor adapter instead of defaulting the authority. -/
theorem descriptor_absent_authority :
    uri? .current [16, 1, 24, 1, 32, 1] = some ⟨"", 1, 1, 1, 0⟩ ∧
      uri? .packedAdapter [16, 1, 24, 1, 32, 1] = none := by decide

/-- The error payload actually decodes as Unavailable with no additional fields. -/
theorem unavailable_bytes :
    status? [8, 14] = some { code := ofUCode .unavailable } ∧
      status { code := ofUCode .unavailable } = [8, 14] := by decide

/-- `req~ustatus-data-model-impl~4`. Unrecognized signed codes, including negative ones, are
retained as raw numbers, never as `Ok` or `Unknown`; an omitted code is `Ok`. -/
theorem unrecognized_retained :
    status? [8, 17] = some { code := 17 } ∧
    status? [8, 255, 255, 255, 255, 255, 255, 255, 255, 255, 1] = some { code := -1 } ∧
    status { code := -1 } = [8, 255, 255, 255, 255, 255, 255, 255, 255, 255, 1] ∧
    (UStatus.mk 17 none []).ucode? = none ∧ (UStatus.mk (-1) none []).ucode? = none ∧
    status? [] = some { code := 0 } := by decide +kernel

/-- A detail without a complete field key fails decoding instead of being accepted as
an opaque Any; a well-formed envelope with an unknown type URL is retained opaquely. -/
theorem any_envelope_checked :
    status? [8, 14, 26, 1, 128] = none ∧
    status? [8, 14, 26, 3, 10, 1, 97] = some { code := 14, details := [[10, 1, 97]] } ∧
    status? [8, 14, 26, 5, 18, 3, 1, 2, 3] =
      some { code := 14, details := [[18, 3, 1, 2, 3]] } := by decide +kernel

/-- An explicit zero and the omitted scalar have the same current-descriptor meaning. -/
theorem uri_default_elision :
    uri? .current [10, 0, 16, 0, 24, 0, 32, 0, 40, 0] = uri? .current [] ∧
    uri ⟨"", 0, 0, 0, 0⟩ = [] := by decide

/-- Diagnostic only. Ordinary last-value merging can conceal an earlier width violation. -/
private def merged (bs : Bytes) : Option UUri :=
  (fields? none bs.length {} bs).bind (convert? .current)

/-- Deliberate negative control: a merge-first reading would keep all four overwritten values,
which the per-occurrence width rules (basics/uri.adoc:121–162) refuse. -/
theorem repeated_widths :
    let xtype : Bytes := [16, 128, 128, 4, 16, 1, 24, 1]
    let instanceId : Bytes := [24, 128, 128, 4, 24, 1]
    let version : Bytes := [32, 128, 2, 32, 1, 24, 1]
    let resource : Bytes := [40, 128, 128, 4, 40, 1, 24, 1]
    merged xtype = some ⟨"", 1, 1, 0, 0⟩ ∧ merged instanceId = some ⟨"", 0, 1, 0, 0⟩ ∧
    merged version = some ⟨"", 0, 1, 1, 0⟩ ∧ merged resource = some ⟨"", 0, 1, 0, 1⟩ ∧
    merged [16, 1, 16, 128, 128, 4, 24, 1] = none ∧
    [xtype, instanceId, version, resource].all (fun bs => (uri? .current bs).isNone) := by
  decide

/-- Finite executable regression vector matrix for unknown-field and balanced-group skipping
across all seven protobuf readers (`uuid?`, `uri?`, `status?`, `anyValid`, `batch?`, `uattributes?`
and `umessage?`), alongside malformed/unclosed/mismatched group and wrong-wire-type controls. -/
theorem unknown_fields_and_groups_skipped :
    uuid? [24, 0] = some ⟨0, 0⟩ ∧
    uuid? [27, 28] = some ⟨0, 0⟩ ∧
    uuid? [8, 1] = none ∧
    uri? .current [48, 0] = some ⟨"", 0, 0, 0, 0⟩ ∧
    uri? .current [51, 52] = some ⟨"", 0, 0, 0, 0⟩ ∧
    status? [8, 17, 32, 1] = some { code := 17 } ∧
    status? [8, 17, 35, 36] = some { code := 17 } ∧
    anyValid [10, 1, 97, 27, 28] = true ∧
    anyValid [10, 1, 97, 27, 35, 36, 28] = true ∧
    anyValid [10, 1, 97, 27] = false ∧
    anyValid [10, 1, 97, 28] = false ∧
    anyValid [10, 1, 97, 27, 36] = false ∧
    anyValid [10, 1, 97, 27, 35, 28, 36] = false ∧
    batch? .current 6 [10, 2, 16, 1, 19, 20] = some [⟨"", 1, 0, 0, 0⟩] ∧
    batch? .current 6 [19, 27, 28, 20] = some [] ∧
    batch? .current 2 [19] = none ∧
    uattributes? .current [107, 108] = some {} ∧
    uattributes? .current [107, 115, 116, 108] = some {} ∧
    uattributes? .current [107] = none ∧
    umessage? .current [27, 28] = some { attributes := {}, payload := none } ∧
    umessage? .current [27, 35, 36, 28] = some { attributes := {}, payload := none } ∧
    umessage? .current [27] = none := by decide +kernel

-- Concrete #guard checks for unknown fields and balanced/malformed groups (01:L11, T08).
#guard uuid? [24, 0] = some ⟨0, 0⟩

#guard uri? .current [48, 0] = some ⟨"", 0, 0, 0, 0⟩

#guard status? [8, 17, 32, 1] = some { code := 17 }

#guard anyValid [10, 1, 97, 27, 28] = true

#guard anyValid [10, 1, 97, 27, 35, 36, 28] = true

#guard anyValid [10, 1, 97, 27] = false

#guard anyValid [10, 1, 97, 27, 36] = false

#guard batch? .current 6 [10, 2, 16, 1, 19, 20] = some [⟨"", 1, 0, 0, 0⟩]

#guard uattributes? .current [107, 115, 116, 108] = some {}

#guard umessage? .current [27, 35, 36, 28] = some { attributes := {}, payload := none }

#guard umessage? .current [27] = none

/-- Finite executable regression vector matrix for enclosing `UMessage` / `UAttributes` submessage
merging of `payload_encoding_id` (`req~uattributes-data-model-proto-read-width~2`) and nested
`source` tag 2 (`req~uri-data-model-proto-read-width-type-id~2`). For the universal quantified
theorems covering arbitrary surrounding fragments, tag 12 and both `source`/`sink` endpoint tags
across all four numeric fields, see `umessage_rejects_overwidth_encoding`,
`umessage_rejects_overwidth_endpoint` and `umessage_fragments_reject_bad_attr` below. -/
theorem umessage_fragment_width_rejected :
    let wideEnc : Bytes := block 10 [96, 128, 128, 4]
    let goodEnc : Bytes := block 10 [96, 1]
    let wideSrc : Bytes := block 10 (block 26 [16, 128, 128, 4])
    let goodSrc : Bytes := block 10 (block 26 [16, 1])
    let fragA : Bytes := block 10 (block 26 (block 10 "vcu.example".toUTF8.toList ++ [16, 1]))
    let fragB : Bytes := block 10 (block 26 [24, 2, 32, 1, 40, 1] ++ [96, 2])
    let mergedMsg : Bytes := fragA ++ fragB ++ block 18 []
    umessage? .current (wideEnc ++ goodEnc) = none ∧
    umessage? .current (goodEnc ++ wideEnc) = none ∧
    umessage? .current (wideSrc ++ goodSrc) = none ∧
    umessage? .current (goodSrc ++ wideSrc) = none ∧
    mergeUUri? .current [[16, 128, 128, 4], [16, 1]] = none ∧
    mergeUUri? .current [[16, 1], [16, 128, 128, 4]] = none ∧
    (umessage? .current mergedMsg).map
        (fun m => (m.attributes.source, m.attributes.encoding, m.payload)) =
      some (some ⟨"vcu.example", 1, 2, 1, 1⟩, some 2, some []) := by decide +kernel

-- Concrete #guard checks for enclosing UMessage submessage-merge width checks.
#guard umessage? .current (block 10 [96, 128, 128, 4] ++ block 10 [96, 1]) = none

#guard umessage? .current
  (block 10 (block 26 [16, 128, 128, 4]) ++ block 10 (block 26 [16, 1])) = none

/-- `dsn~uri-schema-generation-no-default~3`. The ancestor reading separates omitted fields from
explicitly encoded empty or zero ones, including the authority tag. -/
theorem ancestor_presence :
    uri? .packedAdapter [16, 129, 128, 4] = none ∧
    uri? .packedAdapter [10, 0, 16, 129, 128, 4, 24, 0, 32, 0] = some ⟨"", 1, 1, 0, 0⟩ ∧
    uri? .packedAdapter [16, 129, 128, 4, 24, 0, 32, 0] = none ∧
    uri? .packedAdapter [24, 1, 32, 1] = none ∧
    uri? .current [] = uri? .current [24, 0, 32, 0] := by decide

/-- The sealed accept and reject vectors (`dsn~uri-schema-generation-no-default~3`):
`0A 00 10 81 80 04 18 01 20 00` is local/1/1/1/0; without `0A 00` or without `20 00` the
conversion fails. -/
theorem ancestor_vectors :
    uri? .packedAdapter [0x0A, 0x00, 0x10, 0x81, 0x80, 0x04, 0x18, 0x01, 0x20, 0x00] =
      some ⟨"", 1, 1, 1, 0⟩ ∧
    uri? .packedAdapter [0x10, 0x81, 0x80, 0x04, 0x18, 0x01, 0x20, 0x00] = none ∧
    uri? .packedAdapter [0x0A, 0x00, 0x10, 0x81, 0x80, 0x04, 0x18, 0x01] = none := by decide

/-- Stage 5 `dsn~uri-schema-generation-no-default~3` (`basics/uri.adoc:295–330`): a held tag 2
supplies both halves, including a zero instance half (`0A 00 10 01 18 01 20 01` yields type 1,
instance 0 without replacing 0 with 1, so checked operations reject `wellFormed`), and an unknown
tag 5 is skipped without fabricating an omitted required tag 4. -/
theorem ancestor_stage5_vectors :
    uri? .packedAdapter [0x0A, 0x00, 0x10, 0x01, 0x18, 0x01, 0x20, 0x01] =
      some ⟨"", 1, 0, 1, 1⟩ ∧
    (UUri.mk "" 1 0 1 1).wellFormed = false ∧
    uri? .packedAdapter [0x0A, 0x00, 0x10, 0x81, 0x80, 0x04, 0x18, 0x01, 0x20, 0x00, 0x28, 0x00] =
      some ⟨"", 1, 1, 1, 0⟩ ∧
    uri? .packedAdapter [0x0A, 0x00, 0x10, 0x81, 0x80, 0x04, 0x18, 0x01, 0x28, 0x00] = none := by
  decide

-- Concrete #guard verification of Stage 5 dsn~uri-schema-generation-no-default~3.
#guard uri? .packedAdapter [0x0A, 0x00, 0x10, 0x01, 0x18, 0x01, 0x20, 0x01] = some ⟨"", 1, 0, 1, 1⟩

#guard (UUri.mk "" 1 0 1 1).wellFormed = false

-- Check the P25 byte round-trip, absent vs present-empty payload, explicit
-- optional defaults, negative/unknown signed open enums and nested fields.
private def p25WireMsg : WireMessage :=
  { attributes := { kind := 1, encoding := some 0 }, payload := some [] }

private def fullWireMsg : WireMessage :=
  { attributes :=
      { id := some ⟨0, 0⟩
        kind := -99
        source := some ⟨"", 0, 0, 0, 0⟩
        sink := some ⟨"hvac.example", 0x8000, 1, 1, 1⟩
        priority := 8
        ttl := 0
        permissionLevel := some 0
        commstatus := some (-2147483648)
        requestId := some ⟨257, 9⟩
        token := some ""
        traceparent := some ""
        encoding := some 0 }
    payload := some [] }

#guard writeMessage? p25WireMsg = some [10, 4, 16, 1, 96, 0, 18, 0]

#guard (writeMessage? p25WireMsg).bind (umessage? .current) = some p25WireMsg

#guard writeMessage? { attributes := {}, payload := none } = some []

#guard writeMessage? { attributes := {}, payload := some [] } = some [18, 0]

#guard (writeMessage? { attributes := {}, payload := none }) !=
  (writeMessage? { attributes := {}, payload := some [] })

#guard (writeMessage? fullWireMsg).bind (umessage? .current) = some fullWireMsg

#guard (writeAttributes? fullWireMsg.attributes).bind (uattributes? .current) =
  some fullWireMsg.attributes

-- Check the sink major with values 256 and 1 in either order.
#guard umessage? .current
  (block 10 (block 34 [32, 128, 2]) ++ block 10 (block 34 [32, 1])) = none

#guard umessage? .current
  (block 10 (block 34 [32, 1]) ++ block 10 (block 34 [32, 128, 2])) = none

#guard ([26, 34] : List UInt8).all fun ep =>
  ([(16, 65536), (24, 65536), (32, 256), (40, 65536)] : List (UInt8 × Nat)).all fun (t, cap) =>
    let good := block 10 (block ep (scalar t (cap - 1)))
    let bad := block 10 (block ep (scalar t cap))
    (umessage? .current good).isSome && (umessage? .current (bad ++ good)).isNone &&
      (umessage? .current (good ++ bad)).isNone

-- Non-minimal enclosing keys ([138,0]=10, [154,0]=26, [162,0]=34) and
-- lengths ([132,0]=4, [131,0]=3), extraTag12, extraSink, inner-only non-minimal endpoint frames,
-- in-range controls, and later valid overwrites (both orders).
private def extraTag12 : Bytes := [138, 0, 4, 96, 128, 128, 4, 138, 0, 2, 96, 1]

private def extraSink : Bytes := [138, 0, 6, 162, 0, 3, 32, 128, 2, 138, 0, 5, 162, 0, 2, 32, 1]

private def innerNonMinSink : Bytes := block 10 [162, 0, 3, 32, 128, 2, 162, 0, 2, 32, 1]

#guard readVar 5 [138, 0] = some (10, [])

#guard readVar 5 [154, 0] = some (26, [])

#guard readVar 5 [162, 0] = some (34, [])

#guard readBlock [132, 0, 96, 128, 128, 4] = some ([96, 128, 128, 4], [])

#guard (umessage? .current [138, 0, 4, 96, 255, 255, 3, 138, 0, 2, 96, 1]).isSome

#guard (umessage? .current extraTag12).isNone

#guard (umessage? .current [138, 0, 2, 96, 1, 138, 0, 4, 96, 128, 128, 4]).isNone

#guard (umessage? .current [138, 0, 6, 162, 0, 3, 32, 255, 1, 138, 0, 5, 162, 0, 2, 32, 1]).isSome

#guard (umessage? .current extraSink).isNone

#guard (umessage? .current [138, 0, 5, 162, 0, 2, 32, 1, 138, 0, 6, 162, 0, 3, 32, 128, 2]).isNone

#guard (umessage? .current
  [138, 0, 7, 154, 0, 131, 0, 32, 255, 1, 138, 0, 5, 154, 0, 2, 32, 1]).isSome

#guard (umessage? .current
  [138, 0, 7, 154, 0, 131, 0, 32, 128, 2, 138, 0, 5, 154, 0, 2, 32, 1]).isNone

#guard (umessage? .current (block 10 [162, 0, 3, 32, 255, 1, 162, 0, 2, 32, 1])).isSome

#guard (umessage? .current innerNonMinSink).isNone

#guard (umessage? .current [10, 6, 162, 0, 3, 32, 255, 1, 10, 5, 162, 0, 2, 32, 1]).isSome

#guard (umessage? .current [10, 6, 162, 0, 3, 32, 128, 2, 10, 5, 162, 0, 2, 32, 1]).isNone

#guard (umessage? .current [10, 132, 0, 96, 255, 255, 3, 10, 2, 96, 1]).isSome

#guard (umessage? .current [10, 132, 0, 96, 128, 128, 4, 10, 2, 96, 1]).isNone

/-- Direct theorem instantiation proving the non-minimal enclosing `extraTag12` witness (no byte
`10`) is rejected by `umessage_rejects_overwidth_encoding`. -/
theorem extraTag12_rejected_by_general : umessage? .current extraTag12 = none :=
  umessage_rejects_overwidth_encoding .current 0 ({}, none)
    [] [138, 0, 4, 96, 128, 128, 4] [138, 0, 2, 96, 1] [4, 96, 128, 128, 4] []
    [] [96, 128, 128, 4] [] [128, 128, 4] [] 10 96 65536
    rfl (by decide) rfl rfl (by decide) (fun a => ⟨0, a, rfl⟩)
    (by decide) rfl rfl (by decide) (by decide)

/-- Direct theorem instantiation proving the non-minimal enclosing `extraSink` witness (no byte
`10`) is rejected by `umessage_rejects_overwidth_endpoint`. -/
theorem extraSink_rejected_by_general : umessage? .current extraSink = none :=
  umessage_rejects_overwidth_endpoint .current 0 ({}, none)
    [] [138, 0, 6, 162, 0, 3, 32, 128, 2] [138, 0, 5, 162, 0, 2, 32, 1]
    [6, 162, 0, 3, 32, 128, 2] []
    [] [162, 0, 3, 32, 128, 2] [] [3, 32, 128, 2] []
    [] [32, 128, 2] [] [128, 2] [] 10 34 32 256
    rfl (by decide) rfl rfl (by decide) (fun a => ⟨0, a, rfl⟩)
    (by decide) (Or.inr rfl) rfl (by decide) (fun f => ⟨0, f, rfl⟩)
    (by decide) rfl rfl (by decide) (by decide)

/-- Direct theorem instantiation proving the inner-only non-minimal endpoint witness inside
`block 10` is rejected by `umessage_rejects_overwidth_endpoint`. -/
theorem innerNonMinSink_rejected_by_general : umessage? .current innerNonMinSink = none :=
  umessage_rejects_overwidth_endpoint .current 0 ({}, none)
    [] innerNonMinSink [] [11, 162, 0, 3, 32, 128, 2, 162, 0, 2, 32, 1] []
    [] [162, 0, 3, 32, 128, 2] [162, 0, 2, 32, 1] [3, 32, 128, 2] []
    [] [32, 128, 2] [] [128, 2] [] 10 34 32 256
    rfl (by decide) rfl rfl (by decide) (fun a => ⟨0, a, rfl⟩)
    (by decide) (Or.inr rfl) rfl (by decide) (fun f => ⟨0, f, rfl⟩)
    (by decide) rfl rfl (by decide) (by decide)

private def samplePub (tr : Option String) : UMessage :=
  { attributes := some {
      kind := .publish
      id := some ⟨0x03E87000, 0x8000000000000001⟩
      source := some ⟨"device1", 1, 1, 1, 0x8001⟩
      traceparent := tr } }

-- Check sending after a valid write, unknown kind refused at send, malformed
-- bytes stopping before send (`none`), and omitted/empty attributes failing validation at send.
#guard (do
  let a ← (samplePub none).attributes
  let bs ← writeMessage? ⟨toDecoded a, none⟩
  sendBytes .current bs none true none) = some (.handed (samplePub none))

#guard (umessage? .current [10, 2, 16, 99]).any (fun m => m.attributes.kind == 99)

#guard sendBytes .current [10, 2, 16, 99] none true none = some .invalid

#guard sendBytes .current [] none true none = some .invalid

#guard sendBytes .current [10, 0] none true none = some .invalid

#guard sendBytes .current (block 10 [96, 128, 128, 4]) none true none = none

#guard sendBytes .current [255] none true none = none

/-- The protobuf `UAttributes` TTL default elision: an implicit-presence `ttl` (field 6, key 48)
of zero writes no field (the protobuf half of `UPProtocol.Basics.ttl_presence_loss`). -/
theorem ttl_default_elided : scalar 48 0 = [] := by decide

/-- Protobuf announces payload encoding identifier `2`. -/
theorem statusCodec_encoding : statusCodec.encoding = 2 ∧ rpcCodec.encoding = 2 := ⟨rfl, rfl⟩

/-- A protobuf message with no fields is zero octets: the registered `encodeEmpty` is the
rendering of the empty field list, and the fieldless example response is the present empty
payload. -/
theorem statusCodec_encodeEmpty :
    statusCodec.encodeEmpty = renderFields [] ∧ rpcCodec.encodeEmpty = [] ∧
    Basics.Rpc.Outcome.empty.bytes rpcCodec = some [] := ⟨rfl, rfl, rfl⟩

/-- The aborted-status vector used by the codec-parametric execution diagnostics fixture
(`UPProtocol.Thm.Execution.Rpc`). -/
theorem aborted_status_vector :
    writeStatus? ⟨ofUCode .aborted, none, []⟩ = some [8, 10] ∧
    status? [8, 10] = some ⟨ofUCode .aborted, none, []⟩ := by decide

/-- A malformed `Any` detail is not representable, so a protobuf-bound provider never produces a
diagnostic for it; the raw receive serializer still writes a retained status. -/
theorem malformed_detail_vector :
    statusRepresentable ⟨ofUCode .internal, none, [[0]]⟩ = false ∧
    status ⟨-1, none, [[0]]⟩ ≠ [] := by decide

/-- Consumer-side detail interpretation under the Protobuf `UStatus` registration. -/
private abbrev interpretProto := Basics.Rpc.interpret statusCodec

-- Compare matched and diagnostic-only UStatus
-- classification under the Protobuf registration, across matched, omitted-zero,
-- mismatched canonical, unrecognized positive/negative and malformed controls.
#guard interpretProto (some 14) (some 2) (some [8, 14]) true = .failed 14 (.matched { code := 14 })

#guard interpretProto (some 14) (some 2) (some []) true = .failed 14 (.diagnosticOnly { code := 0 })

#guard interpretProto (some 14) (some 2) (some [8, 3]) true =
  .failed 14 (.diagnosticOnly { code := 3 })

#guard interpretProto (some 99) (some 2) (some []) true = .failed 99 (.diagnosticOnly { code := 0 })

#guard interpretProto (some 99) (some 2) (some [8, 99]) true = .failed 99 (.matched { code := 99 })

#guard interpretProto (some (-17)) (some 2) (some (status { code := -17 })) true =
  .failed (-17) (.matched { code := -17 })

#guard interpretProto (some (-17)) (some 2) (some [8, 14]) true =
  .failed (-17) (.diagnosticOnly { code := 14 })

#guard interpretProto (some 14) (some 2) (some [8]) true = .failed 14 .absent

#guard interpretProto (some 14) (some 2) (some [8, 14]) false = .failed 14 .absent

#guard interpretProto (some 14) (some 3) (some [8, 14]) true = .failed 14 .absent

-- Explicit-default schema vectors (relocated from `UPProtocol.Examples.Execution`).
#guard renderFields (statusFields 0 none []) = [8, 0] && status ⟨0, none, []⟩ = [] &&
  status? (renderFields (statusFields 0 none [])) = status? (status ⟨0, none, []⟩)

#guard uri? .current (renderFields (uriFields "" 0 0 0 0)) = some ⟨"", 0, 0, 0, 0⟩ &&
  uri? .current (renderFields (uriFields "" 0 0 0 0)) = uri? .current (uri ⟨"", 0, 0, 0, 0⟩)

#guard status? (renderFields (statusFields 14 (some "offline") [[10, 1, 97]])) =
  some ⟨14, some "offline", [[10, 1, 97]]⟩

-- uSubscription relay payload vectors under this format (the schema fields are checked in
-- `UPProtocol.Examples.Execution`; these are their exact protobuf octets).
#guard renderFields [.message 1 (uriFields "b" 7 1 1 32768)] =
  [10, 13, 10, 1, 98, 16, 7, 24, 1, 32, 1, 40, 128, 128, 2]

#guard renderFields [.message 1 (uriFields "b" 7 1 1 32768), .scalar 3 50] =
  [10, 13, 10, 1, 98, 16, 7, 24, 1, 32, 1, 40, 128, 128, 2, 24, 50]

#guard renderFields [.message 1 (uriFields "b" 7 1 1 32768), .message 3 [.scalar 3 0]] =
  [10, 13, 10, 1, 98, 16, 7, 24, 1, 32, 1, 40, 128, 128, 2, 26, 2, 24, 0]

#guard renderField (.message 1 [.scalar 1 2]) = [10, 2, 8, 2]

#guard renderField (.scalar 2 3) = [16, 3]

#guard renderField (.message 3 [.bytes 2 [8, 1], .scalar 3 50]) = [26, 6, 18, 2, 8, 1, 24, 50]

/-- Protobuf registers under payload encoding identifier 2, and its status codec announces it. -/
theorem statusCodec_encodingId : statusCodec.encoding = encodingId ∧ encodingId = 2 :=
  ⟨rfl, rfl⟩

namespace External
open UPProtocol.Basics

private def omitted : Bytes := [16,1,24,1]

private def explicitZero : Bytes := [10,0,16,1,24,1,32,0]

private def amb : Bytes := [16,1,24,1,32,1,40,128,128,2]

private def codec : Codec := ⟨2,1,.split⟩

private def room : Budget := ⟨128,8,64⟩

#guard addressView .strict omitted == none && addressView .strict explicitZero != none

#guard (addressView .implicitLegacy omitted).map Prod.snd ==
  (addressView .implicitLegacy explicitZero).map Prod.snd

#guard (addressView .implicitLegacy [24,3,32,128,128,2]).map Prod.snd == some ⟨"",0,0,3,32768⟩

#guard (addressView .implicitLegacy [16,1,32,128,128,2]).map Prod.snd == some ⟨"",1,0,0,32768⟩

#guard (addressView .implicitLegacy amb).map Prod.snd == some ⟨"",1,0,1,1⟩

#guard (addressView .split amb).map Prod.snd == some ⟨"",1,1,1,32768⟩

#guard projectAddress .split "local" [(1,2),(3,2)] amb == none

#guard emitAddress .strict ⟨"",1,0,1,0⟩ == some explicitZero

#guard !encodingGate [8] true false 8 && !encodingGate [8] false true 8

#guard payloadLabel true == 1 && payloadLabel false == 2

#guard typedValue "T" (block 10 "type.googleapis.com/T".toUTF8.toList ++ [18,0]) == some []

#guard anyValid [10,1,97] && typedValue "T" [10,1,97] == none

#guard checkedMessage codec codec (some 2) room [10,0] == none

#guard checkedMessage codec codec (some 2) room [18,0] == none

#guard messageParts 2 false [10,0] == some true && messageParts 2 false [18,0] == some false

#guard checkedMessage codec codec (some 8) room [10,2,16,9,10,2,16,1] != none

#guard checkedMessage codec codec (some 8) room [10,2,16,1,10,2,16,9] == none

#guard scanFields (fun _ => 0) 2 room [] [11,20] == none

#guard scanFields (fun _ => 0) 2 room [] [11,12] != none

#guard scanFields (fun _ => 65) 4 room [] [10,0,10,0] == none

#guard readU64 (List.replicate 9 128 ++ [2]) == none

#guard appendChecked [1] [2,3] [4] (some 2) 3 0 false == ⟨[1],[0,0],[0],false⟩

#guard !(appendChecked [1] [2,3] [] (some 2) 3 1 true).ok

#guard !(appendChecked [1] [2,3] [] none 3 0 true).ok

#guard (appendChecked [1] [2,3] [] (some 2) 4 1 true).ok

/-- Opaque payload bytes do not allocate a nested attributes object. -/
theorem payload_opaque : UPProtocol.Wires.Protobuf.External.nested .message 2 = none := rfl

#guard nested .message 1 == some .attributes && nested .status 3 == some .leaf

#guard nested .attributes 3 == some .leaf && nested .attributes 10 == none

private def groupRun (n : Nat) := List.replicate n 11 ++ List.replicate n (12 : UInt8)

#guard scanFields (fun _ => 0) 130 ⟨100,130,64⟩ [] (groupRun 64) != none

#guard scanFields (fun _ => 0) 130 ⟨100,130,64⟩ [] (groupRun 65) == none

#guard scanFields (fun _ => 0) 4 ⟨20,1,64⟩ [] [10,2,16,1] == none

#guard scanFields (fun _ => 0) 4 ⟨20,2,0⟩ [] [10,2,16,1] == none

#guard scanFields (fun _ => 0) 4 ⟨20,2,1⟩ [] [10,2,16,1] == some ⟨18,0,1⟩

#guard fitBlocks [127,128] 2 2 32 294 == some 294

#guard fitBlocks [127,128] 2 2 32 293 == none && fitBlocks [2^31] 1 0 0 (2^32) == none

#guard (statusBounded room [8,17,18,0,26,0]).map (·.code) == some 17

#guard statusBounded room [26,1,128] == none

#guard encodingGate [65535] true true 65535 && !encodingGate [0xE000] false true 0xE000

#guard returnAddress .strict "site" [(1,2),(3,2)] ⟨"site",1,2,1,0⟩ == none

#guard (returnAddress .strict "site" [(1,2)] ⟨"site",1,2,1,0⟩).isSome

#guard checkedMessage codec codec none room [10,2,16,1] == none

#guard checkedMessage codec {codec with generation := 2} (some 4) room [10,2,16,1] == none

end External

end Protobuf

end Wires

end UPProtocol
