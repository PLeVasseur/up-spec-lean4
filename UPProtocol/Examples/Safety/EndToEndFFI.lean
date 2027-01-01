-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Thm.Safety.EndToEndFFI

/-!
# Executable ground tests and concrete regressions for `UPProtocol.Thm.Safety.EndToEndFFI`

Relocated from `UPProtocol.Thm.Safety.EndToEndFFI` so `UPProtocol/Thm/` holds strictly symbolic parameterized theorems.
-/

namespace UPProtocol

namespace Safety

-- Concrete Stage 5 SID guards on short-circuit admission traces:
private def lrc83Channel : Channel :=
  { source := { authorityName := "", typeId := 0x1234, instanceId := 1, major := 1,
                resourceId := 0x8001 },
    resource := 0x8001,
    locality := .named "publisher.example",
    peer := .named "publisher.example",
    dataId := 0x75B13AE9,
    maxInner := 8,
    formats := ⟨0xf001, 0xf002, 0xf003, [0xf004], true⟩,
    increasing := true,
    limit := 2,
    receiverConfigured := .name "publisher.example",
    peerConfigured := .name "publisher.example" }

private def lrc83ZeroTextEnv : Envelope :=
  { attributes :=
      { id := some ⟨⟨(10 <<< 16) ||| 0x7000, by decide⟩, ⟨0x8000000000000000, by decide⟩⟩,
        kind := .publish,
        source := some lrc83Channel.source,
        ttl := ⟨5, by omega⟩,
        encoding := some lrc83Channel.formats.outer },
    metadataBytes := 32,
    payload := some (Array.replicate 32 0) }

-- Zero text bytes (`metadataWorkBytes == 0`) still records all 3 stages on push arrival:
#guard lrc83ZeroTextEnv.metadataWorkBytes == 0

#guard pushCheckTrace lrc83Channel lrc83ZeroTextEnv (some 15) ==
  (none, [.preflight, .ttl, .protection])

-- Expired push offer stops at `[.preflight, .ttl]` (never lists `.protection`):
#guard pushCheckTrace lrc83Channel lrc83ZeroTextEnv (some 16) ==
  (some .expired, [.preflight, .ttl])

-- Expired push take stops at `[.ttl]` with exact stage counts `⟨0, 1, 0, 0⟩`:
#guard (takeSampleCore lrc83Channel {} lrc83ZeroTextEnv (some 16) false).2 == ⟨0, 1, 0, 0⟩

#guard (takeSampleTrace lrc83Channel {} lrc83ZeroTextEnv (some 16) false).2 == [.ttl]

-- Unprotected push take at wall 15 stops at `[.ttl, .protection]` with `⟨0, 1, 1, 0⟩` (no decode):
#guard
  let unprot := { lrc83ZeroTextEnv with
    attributes := { lrc83ZeroTextEnv.attributes with encoding := some lrc83Channel.formats.inner } }
  (takeSampleCore lrc83Channel {} unprot (some 15) false).2 == ⟨0, 1, 1, 0⟩ &&
  (takeSampleTrace lrc83Channel {} unprot (some 15) false).2 == [.ttl, .protection]

-- Passing push take at wall 15 runs TTL once, protection once and decode once (`⟨0, 1, 1, 1⟩`):
#guard (takeSampleCore lrc83Channel {} lrc83ZeroTextEnv (some 15) false).2 == ⟨0, 1, 1, 1⟩

#guard (takeSampleTrace lrc83Channel {} lrc83ZeroTextEnv (some 15) false).2 ==
  [.ttl, .protection, .e2eDecode]

-- Expired pull take stops at `[.preflight, .ttl]` with `⟨1, 1, 0, 0⟩`:
#guard (receiveCore lrc83Channel {} lrc83ZeroTextEnv (some 16) false).2 == ⟨1, 1, 0, 0⟩

#guard (receiveTrace lrc83Channel {} lrc83ZeroTextEnv (some 16) false).2 == [.preflight, .ttl]

end Safety

end UPProtocol
