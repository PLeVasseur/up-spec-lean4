import UPProtocol.Spec.Wires.Lease
import UPProtocol.Spec.Wires.Native
import UPProtocol.Spec.Wires.Serialized
import UPProtocol.Thm.Wires.Protobuf
import UPProtocol.Examples.Wires.XcdrInterop
import UPProtocol.Examples.Wires.Epoch
import UPProtocol.Examples.Wires.Identity
import UPProtocol.Examples.Wires.Lease
import UPProtocol.Examples.Wires.Native
import UPProtocol.Examples.Wires.Profile
import UPProtocol.Examples.Wires.Protobuf
import UPProtocol.Examples.Wires.Rpc
import UPProtocol.Examples.Wires.Serialized
import UPProtocol.Examples.Wires.Slots
import UPProtocol.Examples.Wires.Xcdr

/-!
# Wire examples and frozen vector checks

## Main definitions
The fixtures supply deployment declarations and raw octets. Each NV guard requires corrupt.

## Main theorems
Proofs live under UPProtocol.Thm.Wires. The checks below exercise concrete outcomes.

## up-spec References
* up-l1/wires/e2e-profile-v1-frame-vectors.json (PC, CS, WV, NV and SB records)
* up-l1/wires/e2e-profile-v1-data-id-vectors.json (ID and RJ records)
* up-l1/wires/e2e-profile-v1/native-profile-v1.adoc (req~wire-e2e-native-profile-v1~2)
* basics/uri.adoc, basics/error_model.adoc, basics/uattributes.adoc and basics/umessage.adoc
  (Protobuf byte vectors, relocated from `UPProtocol.Examples.Basics`)
-/

namespace UPProtocol.Wires.Examples
open E2E

private def repeatedName (n : Nat) := String.ofList (List.replicate n 'a')

private def checkID (k : RouteKey) (src : RawSource) (expected digest : Bytes) (n : Nat) :=
  tuple k src == some expected && sha256 expected == digest && deriveID k src == some n

-- ID01 · Publish baseline
private def id01Src : RawSource := ⟨"publisher.example",4660,1,1,32769⟩
private def id01Key : RouteKey :=
  ⟨.publish,32769,none,
    .explicitNone⟩
#guard checkID id01Key id01Src
  (writeBE 28 0x55502d4532452d444154412d4944000101117075626c69736865722e ++
    writeBE 17 0x6578616d706c6512340001018001800100)
  (writeBE 28 0x75b13ae921eff1b36259829a269773278dc1701ed4d9261cad135495 ++
    writeBE 4 0x7f57e013) 0x75b13ae9

-- ID02 · Notification destination A
private def id02Src : RawSource := ⟨"publisher.example",4660,1,1,32769⟩
private def id02Key : RouteKey :=
  ⟨.notification,32769,some ⟨"listener.example",17476,4,1,0⟩,
    .explicitNone⟩
#guard checkID id02Key id02Src
  (writeBE 28 0x55502d4532452d444154412d4944000104117075626c69736865722e ++
    writeBE 28 0x6578616d706c6512340001018001800101106c697374656e65722e65 ++
    writeBE 13 0x78616d706c6544440004010000)
  (writeBE 28 0x8540dbf50b5616b8320393f5a48fd28dade5171ecc557f80dbd23374 ++
    writeBE 4 0x4c019cc7) 0x8540dbf5

-- ID03 · Notification destination B
private def id03Src : RawSource := ⟨"publisher.example",4660,1,1,32769⟩
private def id03Key : RouteKey :=
  ⟨.notification,32769,some ⟨"other.example",17476,4,1,0⟩,
    .explicitNone⟩
#guard checkID id03Key id03Src
  (writeBE 28 0x55502d4532452d444154412d4944000104117075626c69736865722e ++
    writeBE 28 0x6578616d706c65123400010180018001010d6f746865722e6578616d ++
    writeBE 10 0x706c6544440004010000)
  (writeBE 28 0x2cb30f69ee45f8af470fe8c84ebd2bda76023fac5c75e3eedf68e2b6 ++
    writeBE 4 0xec5cc6f9) 0x2cb30f69

-- ID04 · Request client A
private def id04Src : RawSource := ⟨"client.example",8738,2,1,0⟩
private def id04Key : RouteKey :=
  ⟨.request,257,some ⟨"server.example",13107,3,2,257⟩,
    .explicitNone⟩
#guard checkID id04Key id04Src
  (writeBE 28 0x55502d4532452d444154412d49440001020e636c69656e742e657861 ++
    writeBE 28 0x6d706c65222200020100000101010e7365727665722e6578616d706c ++
    writeBE 8 0x6533330003020101)
  (writeBE 28 0x7bf8989339a39829e56958494820155ab52e11ae32bf5ad79c8c527a ++
    writeBE 4 0x16fdda57) 0x7bf89893

-- ID05 · Request client B
private def id05Src : RawSource := ⟨"client.example",8738,3,1,0⟩
private def id05Key : RouteKey :=
  ⟨.request,257,some ⟨"server.example",13107,3,2,257⟩,
    .explicitNone⟩
#guard checkID id05Key id05Src
  (writeBE 28 0x55502d4532452d444154412d49440001020e636c69656e742e657861 ++
    writeBE 28 0x6d706c65222200030100000101010e7365727665722e6578616d706c ++
    writeBE 8 0x6533330003020101)
  (writeBE 28 0x3929f5eeddd8c8217be958736776cbe3dccc1089d3911a9d92cf56fd ++
    writeBE 4 0x00e0d14f) 0x3929f5ee

-- ID06 · Response, independent of caller sink
private def id06Src : RawSource := ⟨"server.example",13107,3,2,257⟩
private def id06Key : RouteKey :=
  ⟨.response,257,none,
    .explicitNone⟩
#guard checkID id06Key id06Src
  (writeBE 28 0x55502d4532452d444154412d49440001030e7365727665722e657861 ++
    writeBE 14 0x6d706c6533330003020101010100)
  (writeBE 28 0xd3bf92a1cc547ac438682235def790edbc0ccf7e61ca67931e4a9c84 ++
    writeBE 4 0xa93e45d2) 0xd3bf92a1

-- ID07 · Empty authority under named context
private def id07Src : RawSource := ⟨"",4660,1,1,32769⟩
private def id07Key : RouteKey :=
  ⟨.publish,32769,none,
    .named "publisher.example"⟩
#guard checkID id07Key id07Src
  (writeBE 28 0x55502d4532452d444154412d4944000101117075626c69736865722e ++
    writeBE 17 0x6578616d706c6512340001018001800100)
  (writeBE 28 0x75b13ae921eff1b36259829a269773278dc1701ed4d9261cad135495 ++
    writeBE 4 0x7f57e013) 0x75b13ae9

-- ID08 · Empty authority with no context
private def id08Src : RawSource := ⟨"",4660,1,1,32769⟩
private def id08Key : RouteKey :=
  ⟨.publish,32769,none,
    .explicitNone⟩
#guard checkID id08Key id08Src
  (writeBE 28 0x55502d4532452d444154412d49440001010012340001018001800100)
  (writeBE 28 0x2224db21875de392f872c88e01628ab0c39833a15086f907f6927a3f ++
    writeBE 4 0x7e31bbc6) 0x2224db21

-- ID09 · Explicit authority with unrelated local context
private def id09Src : RawSource := ⟨"publisher.example",4660,1,1,32769⟩
private def id09Key : RouteKey :=
  ⟨.publish,32769,none,
    .named "elsewhere.example"⟩
#guard checkID id09Key id09Src
  (writeBE 28 0x55502d4532452d444154412d4944000101117075626c69736865722e ++
    writeBE 17 0x6578616d706c6512340001018001800100)
  (writeBE 28 0x75b13ae921eff1b36259829a269773278dc1701ed4d9261cad135495 ++
    writeBE 4 0x7f57e013) 0x75b13ae9

-- ID10 · IPv4 authority
private def id10Src : RawSource := ⟨"192.0.2.1",4660,1,1,32769⟩
private def id10Key : RouteKey :=
  ⟨.publish,32769,none,
    .explicitNone⟩
#guard checkID id10Key id10Src
  (writeBE 28 0x55502d4532452d444154412d4944000101093139322e302e322e3112 ++
    writeBE 9 0x340001018001800100)
  (writeBE 28 0xc5e45c7d7656b5e5640dc5e6533ebf24e757c372cae45fe0cba8efa9 ++
    writeBE 4 0xe3847640) 0xc5e45c7d

-- ID11 · Numeric-looking registered name, no IPv4 reinterpretation
private def id11Src : RawSource := ⟨"192.000.2.1",4660,1,1,32769⟩
private def id11Key : RouteKey :=
  ⟨.publish,32769,none,
    .explicitNone⟩
#guard checkID id11Key id11Src
  (writeBE 28 0x55502d4532452d444154412d49440001010b3139322e3030302e322e ++
    writeBE 11 0x3112340001018001800100)
  (writeBE 28 0xa6dde4c25ebe6843d96c46a5269707cfa4484ec00399883a3fc6f0bb ++
    writeBE 4 0x1bc43113) 0xa6dde4c2

-- ID12 · Compressed IPv6
private def id12Src : RawSource := ⟨"[2001:db8::1]",4660,1,1,32769⟩
private def id12Key : RouteKey :=
  ⟨.publish,32769,none,
    .explicitNone⟩
#guard checkID id12Key id12Src
  (writeBE 28 0x55502d4532452d444154412d4944000101295b323030313a30646238 ++
    writeBE 28 0x3a303030303a303030303a303030303a303030303a303030303a3030 ++
    writeBE 13 0x30315d12340001018001800100)
  (writeBE 28 0x6c5e75e2630bfbb65f106c445af7395a27a854fa07eb0d0b2b5d1e7a ++
    writeBE 4 0x1103fdbf) 0x6c5e75e2

-- ID13 · Same IPv6 in full uppercase spelling
private def id13Src : RawSource := ⟨"[2001:0DB8:0000:0000:0000:0000:0000:0001]",4660,1,1,32769⟩
private def id13Key : RouteKey :=
  ⟨.publish,32769,none,
    .explicitNone⟩
#guard checkID id13Key id13Src
  (writeBE 28 0x55502d4532452d444154412d4944000101295b323030313a30646238 ++
    writeBE 28 0x3a303030303a303030303a303030303a303030303a303030303a3030 ++
    writeBE 13 0x30315d12340001018001800100)
  (writeBE 28 0x6c5e75e2630bfbb65f106c445af7395a27a854fa07eb0d0b2b5d1e7a ++
    writeBE 4 0x1103fdbf) 0x6c5e75e2

-- ID14 · IPv4-embedded IPv6
private def id14Src : RawSource := ⟨"[::ffff:192.0.2.1]",4660,1,1,32769⟩
private def id14Key : RouteKey :=
  ⟨.publish,32769,none,
    .explicitNone⟩
#guard checkID id14Key id14Src
  (writeBE 28 0x55502d4532452d444154412d4944000101295b303030303a30303030 ++
    writeBE 28 0x3a303030303a303030303a303030303a666666663a633030303a3032 ++
    writeBE 13 0x30315d12340001018001800100)
  (writeBE 28 0x09b5f5ed646ba8acc4ffaf519900f728becca7cf095c05489b0aad24 ++
    writeBE 4 0x1e0934ea) 0x09b5f5ed

-- ID15 · Same IPv6 without dotted suffix
private def id15Src : RawSource := ⟨"[0:0:0:0:0:ffff:c000:201]",4660,1,1,32769⟩
private def id15Key : RouteKey :=
  ⟨.publish,32769,none,
    .explicitNone⟩
#guard checkID id15Key id15Src
  (writeBE 28 0x55502d4532452d444154412d4944000101295b303030303a30303030 ++
    writeBE 28 0x3a303030303a303030303a303030303a666666663a633030303a3032 ++
    writeBE 13 0x30315d12340001018001800100)
  (writeBE 28 0x09b5f5ed646ba8acc4ffaf519900f728becca7cf095c05489b0aad24 ++
    writeBE 4 0x1e0934ea) 0x09b5f5ed

-- ID16 · IPvFuture with uppercase characters
private def id16Src : RawSource := ⟨"[vA.Foo:BAR]",4660,1,1,32769⟩
private def id16Key : RouteKey :=
  ⟨.publish,32769,none,
    .explicitNone⟩
#guard checkID id16Key id16Src
  (writeBE 28 0x55502d4532452d444154412d49440001010c5b76612e666f6f3a6261 ++
    writeBE 12 0x725d12340001018001800100)
  (writeBE 28 0xa4ce535b76c837795a0c415f30b755ca787adb9786715e7c5f0890db ++
    writeBE 4 0x6100311b) 0xa4ce535b

-- ID17 · Same IPvFuture lowercase spelling
private def id17Src : RawSource := ⟨"[va.foo:bar]",4660,1,1,32769⟩
private def id17Key : RouteKey :=
  ⟨.publish,32769,none,
    .explicitNone⟩
#guard checkID id17Key id17Src
  (writeBE 28 0x55502d4532452d444154412d49440001010c5b76612e666f6f3a6261 ++
    writeBE 12 0x725d12340001018001800100)
  (writeBE 28 0xa4ce535b76c837795a0c415f30b755ca787adb9786715e7c5f0890db ++
    writeBE 4 0x6100311b) 0xa4ce535b

-- ID18 · Registered name trailing dot retained
private def id18Src : RawSource := ⟨"publisher.example.",4660,1,1,32769⟩
private def id18Key : RouteKey :=
  ⟨.publish,32769,none,
    .explicitNone⟩
#guard checkID id18Key id18Src
  (writeBE 28 0x55502d4532452d444154412d4944000101127075626c69736865722e ++
    writeBE 18 0x6578616d706c652e12340001018001800100)
  (writeBE 28 0x146920b783b8f0533928e24068e126cd3341f97deb41e6c1bce75408 ++
    writeBE 4 0x16030001) 0x146920b7

-- ID19 · Maximum-length canonical request tuple
private def id19Src : RawSource := ⟨repeatedName 128,4660,1,1,0⟩
private def id19Key : RouteKey :=
  ⟨.request,257,some ⟨String.ofList (List.replicate 128 'b'),4660,1,1,257⟩,
    .explicitNone⟩
#guard checkID id19Key id19Src
  (writeBE 28 0x55502d4532452d444154412d49440001028061616161616161616161 ++
    writeBE 28 0x61616161616161616161616161616161616161616161616161616161 ++
    writeBE 28 0x61616161616161616161616161616161616161616161616161616161 ++
    writeBE 28 0x61616161616161616161616161616161616161616161616161616161 ++
    writeBE 28 0x61616161616161616161616161616161616161616161616161616161 ++
    writeBE 28 0x61616161616112340001010000010101806262626262626262626262 ++
    writeBE 28 0x62626262626262626262626262626262626262626262626262626262 ++
    writeBE 28 0x62626262626262626262626262626262626262626262626262626262 ++
    writeBE 28 0x62626262626262626262626262626262626262626262626262626262 ++
    writeBE 28 0x62626262626262626262626262626262626262626262626262626262 ++
    writeBE 12 0x626262626212340001010101)
  (writeBE 28 0x1557397f81942c582aff1c75a0719cd58837245643adfc2edcb84c9d ++
    writeBE 4 0x1fb3c60d) 0x1557397f

-- ID20 · Named context applied to sender and fixed sink
private def id20Src : RawSource := ⟨"",8738,2,1,0⟩
private def id20Key : RouteKey :=
  ⟨.request,257,some ⟨"",13107,3,2,257⟩,
    .named "local.example"⟩
#guard checkID id20Key id20Src
  (writeBE 28 0x55502d4532452d444154412d49440001020d6c6f63616c2e6578616d ++
    writeBE 28 0x706c65222200020100000101010d6c6f63616c2e6578616d706c6533 ++
    writeBE 6 0x330003020101)
  (writeBE 28 0x180878930da5ff30e050e50bd1c1d1d573ec638f529265aa4b1b512c ++
    writeBE 4 0x01a7ebff) 0x18087893

-- ID21 · Explicit equivalent of both contextual names
private def id21Src : RawSource := ⟨"local.example",8738,2,1,0⟩
private def id21Key : RouteKey :=
  ⟨.request,257,some ⟨"local.example",13107,3,2,257⟩,
    .explicitNone⟩
#guard checkID id21Key id21Src
  (writeBE 28 0x55502d4532452d444154412d49440001020d6c6f63616c2e6578616d ++
    writeBE 28 0x706c65222200020100000101010d6c6f63616c2e6578616d706c6533 ++
    writeBE 6 0x330003020101)
  (writeBE 28 0x180878930da5ff30e050e50bd1c1d1d573ec638f529265aa4b1b512c ++
    writeBE 4 0x01a7ebff) 0x18087893

-- ID22 · IPvFuture version leading zeros retained
private def id22Src : RawSource := ⟨"[v0a.foo:bar]",4660,1,1,32769⟩
private def id22Key : RouteKey :=
  ⟨.publish,32769,none,
    .explicitNone⟩
#guard checkID id22Key id22Src
  (writeBE 28 0x55502d4532452d444154412d49440001010d5b7630612e666f6f3a62 ++
    writeBE 13 0x61725d12340001018001800100)
  (writeBE 28 0x8ddc4a802321692c790143b380b2a26b448a5c15ff10ed8c611f7b5b ++
    writeBE 4 0x9f9b68d1) 0x8ddc4a80

-- ID23 · Collision witness sender A
private def id23Src : RawSource := ⟨"n16531.example",4660,1,1,32769⟩
private def id23Key : RouteKey :=
  ⟨.publish,32769,none,
    .explicitNone⟩
#guard checkID id23Key id23Src
  (writeBE 28 0x55502d4532452d444154412d49440001010e6e31363533312e657861 ++
    writeBE 14 0x6d706c6512340001018001800100)
  (writeBE 28 0x42869db0f8adff0a32ea03cee89458b80d9cf761ae6adf94c810c1e8 ++
    writeBE 4 0x2384f3a5) 0x42869db0

-- ID24 · Collision witness sender B
private def id24Src : RawSource := ⟨"n86120.example",4660,1,1,32769⟩
private def id24Key : RouteKey :=
  ⟨.publish,32769,none,
    .explicitNone⟩
#guard checkID id24Key id24Src
  (writeBE 28 0x55502d4532452d444154412d49440001010e6e38363132302e657861 ++
    writeBE 14 0x6d706c6512340001018001800100)
  (writeBE 28 0x42869db02230d7581a6d3f612092ed9f551e9274f60527b647b0c528 ++
    writeBE 4 0xd32b9379) 0x42869db0

-- ID25 · Short-octet IPv4-mapped IPv6
private def id25Src : RawSource := ⟨"[::ffff:1.2.3.4]",4660,1,1,32769⟩
private def id25Key : RouteKey :=
  ⟨.publish,32769,none,
    .explicitNone⟩
#guard checkID id25Key id25Src
  (writeBE 28 0x55502d4532452d444154412d4944000101295b303030303a30303030 ++
    writeBE 28 0x3a303030303a303030303a303030303a666666663a303130323a3033 ++
    writeBE 13 0x30345d12340001018001800100)
  (writeBE 28 0x141eaadadba12a8560c16bd4775d46107dd4ec740098756cd6925f1f ++
    writeBE 4 0x5386780a) 0x141eaada

-- ID26 · Uppercase V IPvFuture introducer
private def id26Src : RawSource := ⟨"[VA.Foo:BAR]",4660,1,1,32769⟩
private def id26Key : RouteKey :=
  ⟨.publish,32769,none,
    .explicitNone⟩
#guard checkID id26Key id26Src
  (writeBE 28 0x55502d4532452d444154412d49440001010c5b76612e666f6f3a6261 ++
    writeBE 12 0x725d12340001018001800100)
  (writeBE 28 0xa4ce535b76c837795a0c415f30b755ca787adb9786715e7c5f0890db ++
    writeBE 4 0x6100311b) 0xa4ce535b

-- ID27 · Valid distinct topic source and established route resources
private def id27Src : RawSource := ⟨"publisher.example",4660,1,1,32770⟩
private def id27Key : RouteKey :=
  ⟨.publish,32769,none,
    .explicitNone⟩
#guard checkID id27Key id27Src
  (writeBE 28 0x55502d4532452d444154412d4944000101117075626c69736865722e ++
    writeBE 17 0x6578616d706c6512340001018002800100)
  (writeBE 28 0x072edbdc067deb81ec54841033bb0085eeb4b16190102c36a160c322 ++
    writeBE 4 0xf3bb4b6e) 0x072edbdc

-- ID28 · Valid distinct response source and established route methods
private def id28Src : RawSource := ⟨"server.example",13107,3,2,258⟩
private def id28Key : RouteKey :=
  ⟨.response,257,none,
    .explicitNone⟩
#guard checkID id28Key id28Src
  (writeBE 28 0x55502d4532452d444154412d49440001030e7365727665722e657861 ++
    writeBE 14 0x6d706c6533330003020102010100)
  (writeBE 28 0xe5986b191f7e24b12166b6a7b43c0972b8ac85384f59bbb257e866c2 ++
    writeBE 4 0x3bf0477e) 0xe5986b19

-- ID29 · Valid distinct request sink and route methods for diagnostic derivation
private def id29Src : RawSource := ⟨"client.example",8738,2,1,0⟩
private def id29Key : RouteKey :=
  ⟨.request,257,some ⟨"server.example",13107,3,2,258⟩,
    .explicitNone⟩
#guard checkID id29Key id29Src
  (writeBE 28 0x55502d4532452d444154412d49440001020e636c69656e742e657861 ++
    writeBE 28 0x6d706c65222200020100000101010e7365727665722e6578616d706c ++
    writeBE 8 0x6533330003020102)
  (writeBE 28 0x3199b72ec8347623623bcb1c33c28590bc4ca62629c4246be4dfec4d ++
    writeBE 4 0xee004acb) 0x3199b72e

-- ID30 · Topic lower resource boundary
private def id30Src : RawSource := ⟨"publisher.example",4660,1,1,32768⟩
private def id30Key : RouteKey :=
  ⟨.publish,32768,none,
    .explicitNone⟩
#guard checkID id30Key id30Src
  (writeBE 28 0x55502d4532452d444154412d4944000101117075626c69736865722e ++
    writeBE 17 0x6578616d706c6512340001018000800000)
  (writeBE 28 0xfabfab48b60c593bd9e143d7a5ab78b2e8fa42fa16f329ab1dc32dc8 ++
    writeBE 4 0xc4b68d8e) 0xfabfab48

-- ID31 · Topic upper resource and maximum scalar boundaries
private def id31Src : RawSource := ⟨"publisher.example",65534,65534,254,65534⟩
private def id31Key : RouteKey :=
  ⟨.publish,65534,none,
    .explicitNone⟩
#guard checkID id31Key id31Src
  (writeBE 28 0x55502d4532452d444154412d4944000101117075626c69736865722e ++
    writeBE 17 0x6578616d706c65fffefffefefffefffe00)
  (writeBE 28 0x497231e80fbc23a95917597b166bb1f8acb13bebb001a07297b4f525 ++
    writeBE 4 0x00c9ba0d) 0x497231e8

-- ID32 · Method lower resource boundary
private def id32Src : RawSource := ⟨"server.example",13107,3,2,1⟩
private def id32Key : RouteKey :=
  ⟨.response,1,none,
    .explicitNone⟩
#guard checkID id32Key id32Src
  (writeBE 28 0x55502d4532452d444154412d49440001030e7365727665722e657861 ++
    writeBE 14 0x6d706c6533330003020001000100)
  (writeBE 28 0x6188166e7461d2b71268c17488588a054c520ddc230ea686fec71a84 ++
    writeBE 4 0x1d5411d0) 0x6188166e

-- ID33 · Method upper resource boundary
private def id33Src : RawSource := ⟨"server.example",13107,3,2,32767⟩
private def id33Key : RouteKey :=
  ⟨.response,32767,none,
    .explicitNone⟩
#guard checkID id33Key id33Src
  (writeBE 28 0x55502d4532452d444154412d49440001030e7365727665722e657861 ++
    writeBE 14 0x6d706c6533330003027fff7fff00)
  (writeBE 28 0x5547a00fbce464925b14aadc0ccf2a2f2187927c2a057578ea23015b ++
    writeBE 4 0xa0a4a185) 0x5547a00f

-- ID34 · Locality collision empty sender under context A
private def id34Src : RawSource := ⟨"",4660,1,1,32769⟩
private def id34Key : RouteKey :=
  ⟨.publish,32769,none,
    .named "n16531.example"⟩
#guard checkID id34Key id34Src
  (writeBE 28 0x55502d4532452d444154412d49440001010e6e31363533312e657861 ++
    writeBE 14 0x6d706c6512340001018001800100)
  (writeBE 28 0x42869db0f8adff0a32ea03cee89458b80d9cf761ae6adf94c810c1e8 ++
    writeBE 4 0x2384f3a5) 0x42869db0

-- ID35 · Locality collision empty sender under context B
private def id35Src : RawSource := ⟨"",4660,1,1,32769⟩
private def id35Key : RouteKey :=
  ⟨.publish,32769,none,
    .named "n86120.example"⟩
#guard checkID id35Key id35Src
  (writeBE 28 0x55502d4532452d444154412d49440001010e6e38363132302e657861 ++
    writeBE 14 0x6d706c6512340001018001800100)
  (writeBE 28 0x42869db02230d7581a6d3f612092ed9f551e9274f60527b647b0c528 ++
    writeBE 4 0xd32b9379) 0x42869db0

-- ID36 · Noncolliding locality control
private def id36Src : RawSource := ⟨"",4660,1,1,32769⟩
private def id36Key : RouteKey :=
  ⟨.publish,32769,none,
    .named "n16532.example"⟩
#guard checkID id36Key id36Src
  (writeBE 28 0x55502d4532452d444154412d49440001010e6e31363533322e657861 ++
    writeBE 14 0x6d706c6512340001018001800100)
  (writeBE 28 0x1944f8efa46a552fc20efe24354b3593e8af84bca6c97c0cf4cb2343 ++
    writeBE 4 0x11940d48) 0x1944f8ef

-- ID37 · Explicit source and contextual Notification sink
private def id37Src : RawSource := ⟨"publisher.example",4660,1,1,32769⟩
private def id37Key : RouteKey :=
  ⟨.notification,32769,some ⟨"",17476,4,1,0⟩,
    .named "local.example"⟩
#guard checkID id37Key id37Src
  (writeBE 28 0x55502d4532452d444154412d4944000104117075626c69736865722e ++
    writeBE 28 0x6578616d706c65123400010180018001010d6c6f63616c2e6578616d ++
    writeBE 10 0x706c6544440004010000)
  (writeBE 28 0x0ea515a0a7a008aad79909f0ee080640429a4784ae517615a2050577 ++
    writeBE 4 0xf2252906) 0x0ea515a0

-- ID38 · Explicit source and contextual Request method sink
private def id38Src : RawSource := ⟨"client.example",8738,2,1,0⟩
private def id38Key : RouteKey :=
  ⟨.request,257,some ⟨"",13107,3,2,257⟩,
    .named "local.example"⟩
#guard checkID id38Key id38Src
  (writeBE 28 0x55502d4532452d444154412d49440001020e636c69656e742e657861 ++
    writeBE 28 0x6d706c65222200020100000101010d6c6f63616c2e6578616d706c65 ++
    writeBE 7 0x33330003020101)
  (writeBE 28 0xa58c0343498226c207db0813b99284d2710b1591f72c032e597d18af ++
    writeBE 4 0x8aa03f6f) 0xa58c0343

-- RJ01 · authority_domain
private def rj01Src : RawSource := ⟨"*",4660,1,1,32769⟩
private def rj01Key : RouteKey :=
  ⟨.publish,32769,none,
    .explicitNone⟩
#guard (deriveID rj01Key rj01Src).isNone

-- RJ02 · authority_domain
private def rj02Src : RawSource := ⟨"bad%2Eexample",4660,1,1,32769⟩
private def rj02Key : RouteKey :=
  ⟨.publish,32769,none,
    .explicitNone⟩
#guard (deriveID rj02Key rj02Src).isNone

-- RJ03 · authority_domain
private def rj03Src : RawSource := ⟨"Upper.example",4660,1,1,32769⟩
private def rj03Key : RouteKey :=
  ⟨.publish,32769,none,
    .explicitNone⟩
#guard (deriveID rj03Key rj03Src).isNone

-- RJ04 · authority_domain
private def rj04Src : RawSource := ⟨"[fe80::1%25eth0]",4660,1,1,32769⟩
private def rj04Key : RouteKey :=
  ⟨.publish,32769,none,
    .explicitNone⟩
#guard (deriveID rj04Key rj04Src).isNone

-- RJ05 · authority_domain
private def rj05Src : RawSource := ⟨"name:123",4660,1,1,32769⟩
private def rj05Key : RouteKey :=
  ⟨.publish,32769,none,
    .explicitNone⟩
#guard (deriveID rj05Key rj05Src).isNone

-- RJ06 · authority_domain
private def rj06Src : RawSource := ⟨"user@name",4660,1,1,32769⟩
private def rj06Key : RouteKey :=
  ⟨.publish,32769,none,
    .explicitNone⟩
#guard (deriveID rj06Key rj06Src).isNone

-- RJ07 · authority_domain
private def rj07Src : RawSource := ⟨"é.example",4660,1,1,32769⟩
private def rj07Key : RouteKey :=
  ⟨.publish,32769,none,
    .explicitNone⟩
#guard (deriveID rj07Key rj07Src).isNone

-- RJ08 · authority_domain
private def rj08Src : RawSource := ⟨repeatedName 129,4660,1,1,32769⟩
private def rj08Key : RouteKey :=
  ⟨.publish,32769,none,
    .explicitNone⟩
#guard (deriveID rj08Key rj08Src).isNone

-- RJ09 · numeric_domain
private def rj09Src : RawSource := ⟨"valid.example",65535,1,1,32769⟩
private def rj09Key : RouteKey :=
  ⟨.publish,32769,none,
    .explicitNone⟩
#guard (deriveID rj09Key rj09Src).isNone

-- RJ10 · numeric_domain
private def rj10Src : RawSource := ⟨"valid.example",4660,0,1,32769⟩
private def rj10Key : RouteKey :=
  ⟨.publish,32769,none,
    .explicitNone⟩
#guard (deriveID rj10Key rj10Src).isNone

-- RJ11 · numeric_domain
private def rj11Src : RawSource := ⟨"valid.example",4660,1,255,32769⟩
private def rj11Key : RouteKey :=
  ⟨.publish,32769,none,
    .explicitNone⟩
#guard (deriveID rj11Key rj11Src).isNone

-- RJ12 · sink_presence
private def rj12Src : RawSource := ⟨"valid.example",4660,1,1,32769⟩
private def rj12Key : RouteKey :=
  ⟨.publish,32769,some ⟨"unused.example",4660,1,1,32769⟩,
    .explicitNone⟩
#guard (deriveID rj12Key rj12Src).isNone

-- RJ13 · sink_presence
private def rj13Src : RawSource := ⟨"valid.example",4660,1,1,32769⟩
private def rj13Key : RouteKey :=
  ⟨.notification,32769,none,
    .explicitNone⟩
#guard (deriveID rj13Key rj13Src).isNone

-- RJ14 · empty_named_context
private def rj14Src : RawSource := ⟨"valid.example",4660,1,1,32769⟩
private def rj14Key : RouteKey :=
  ⟨.publish,32769,none,
    .named ""⟩
#guard (deriveID rj14Key rj14Src).isNone

-- RJ15 · authority_domain
private def rj15Src : RawSource := ⟨"[v1.]",4660,1,1,32769⟩
private def rj15Key : RouteKey :=
  ⟨.publish,32769,none,
    .explicitNone⟩
#guard (deriveID rj15Key rj15Src).isNone

-- RJ16 · topic_resource_domain
private def rj16Src : RawSource := ⟨"valid.example",4660,1,1,32767⟩
private def rj16Key : RouteKey :=
  ⟨.publish,32769,none,
    .explicitNone⟩
#guard (deriveID rj16Key rj16Src).isNone

-- RJ17 · topic_resource_domain
private def rj17Src : RawSource := ⟨"valid.example",4660,1,1,32769⟩
private def rj17Key : RouteKey :=
  ⟨.publish,32767,none,
    .explicitNone⟩
#guard (deriveID rj17Key rj17Src).isNone

-- RJ18 · numeric_domain
private def rj18Src : RawSource := ⟨"valid.example",4660,1,1,65535⟩
private def rj18Key : RouteKey :=
  ⟨.publish,32769,none,
    .explicitNone⟩
#guard (deriveID rj18Key rj18Src).isNone

-- RJ19 · numeric_domain
private def rj19Src : RawSource := ⟨"valid.example",4660,1,1,32769⟩
private def rj19Key : RouteKey :=
  ⟨.publish,65535,none,
    .explicitNone⟩
#guard (deriveID rj19Key rj19Src).isNone

-- RJ20 · notification_sink_resource
private def rj20Src : RawSource := ⟨"valid.example",4660,1,1,32769⟩
private def rj20Key : RouteKey :=
  ⟨.notification,32769,some ⟨"sink.example",4660,1,1,1⟩,
    .explicitNone⟩
#guard (deriveID rj20Key rj20Src).isNone

-- RJ21 · request_resource_domain
private def rj21Src : RawSource := ⟨"client.example",4660,1,1,1⟩
private def rj21Key : RouteKey :=
  ⟨.request,1,some ⟨"server.example",4660,1,1,1⟩,
    .explicitNone⟩
#guard (deriveID rj21Key rj21Src).isNone

-- RJ22 · request_resource_domain
private def rj22Src : RawSource := ⟨"client.example",4660,1,1,0⟩
private def rj22Key : RouteKey :=
  ⟨.request,1,some ⟨"server.example",4660,1,1,0⟩,
    .explicitNone⟩
#guard (deriveID rj22Key rj22Src).isNone

-- RJ23 · response_resource_domain
private def rj23Src : RawSource := ⟨"server.example",4660,1,1,0⟩
private def rj23Key : RouteKey :=
  ⟨.response,1,none,
    .explicitNone⟩
#guard (deriveID rj23Key rj23Src).isNone

-- RJ24 · response_resource_domain
private def rj24Src : RawSource := ⟨"server.example",4660,1,1,32768⟩
private def rj24Key : RouteKey :=
  ⟨.response,1,none,
    .explicitNone⟩
#guard (deriveID rj24Key rj24Src).isNone

-- RJ25 · method_resource_domain
private def rj25Src : RawSource := ⟨"server.example",4660,1,1,1⟩
private def rj25Key : RouteKey :=
  ⟨.response,32768,none,
    .explicitNone⟩
#guard (deriveID rj25Key rj25Src).isNone

-- RJ26 · numeric_domain
private def rj26Src : RawSource := ⟨"valid.example",4660,65535,1,32769⟩
private def rj26Key : RouteKey :=
  ⟨.publish,32769,none,
    .explicitNone⟩
#guard (deriveID rj26Key rj26Src).isNone

-- RJ27 · numeric_domain
private def rj27Src : RawSource := ⟨"valid.example",4660,1,-1,32769⟩
private def rj27Key : RouteKey :=
  ⟨.publish,32769,none,
    .explicitNone⟩
#guard (deriveID rj27Key rj27Src).isNone

-- RJ28 · message_kind
private def rj28Src : RawSource := ⟨"valid.example",4660,1,1,32769⟩
private def rj28Key : RouteKey :=
  ⟨.unspecified,32769,none,
    .explicitNone⟩
#guard (deriveID rj28Key rj28Src).isNone

-- RJ29 · method_resource_domain
private def rj29Src : RawSource := ⟨"client.example",4660,1,1,0⟩
private def rj29Key : RouteKey :=
  ⟨.request,0,some ⟨"server.example",4660,1,1,1⟩,
    .explicitNone⟩
#guard (deriveID rj29Key rj29Src).isNone

-- RJ30 · tuple_fields
private def rj30Src : RawSource := ⟨"valid.example",4660,1,1,32769⟩
private def rj30Key : RouteKey :=
  ⟨.publish,32769,none,
    .missing⟩
#guard (deriveID rj30Key rj30Src).isNone

-- Different senders collide. Differing locality records must fail even before hashing.
private def relation (name : String) (k : RouteKey) (s : RawSource) : Relation :=
  ⟨name,s,k,.ofLocality k.locality⟩

private def plan (key : RouteKey) (src : RawSource) : Plan :=
  ⟨key,[relation "sender" key src],.ofLocality key.locality⟩

#guard (configureRoute ⟨id23Key,[relation "A" id23Key id23Src,relation "B" id24Key id24Src],
  .unconfigured⟩).isNone
#guard (checkRelation (plan id34Key id34Src) (relation "B" id35Key id35Src)).toOption.isNone
#guard (checkRelation (plan id27Key id27Src) (relation "bad" id27Key id27Src)).toOption.isNone

private def policy (route : Replay.Route) : Replay.Policy :=
  ⟨route,false,false,⟨2,by decide,by decide⟩⟩
private def table (k : RouteKey) (src : RawSource) : Replay.Table :=
  {plan := plan k src, policy := fun _ => policy (if k.kind == .request then .request else .topic)}
private def sent : Stamp := ⟨0x000102030405,0x0102030405060708090a⟩
private def tenure : Rpc.Tenure := ⟨257,7,1⟩
private def client : Rpc.Client :=
  {tenure, plan := plan id06Key id06Src, clientID := 0x7bf89893, sent, deadline := 30}

-- PC01
#guard crc (writeBE 9 0x313233343536373839) == 0x995dc9bbdf1939fa
-- PC02
#guard crc (writeBE 4 0x00000000) == 0xf4a586351e1b9f4b
-- PC03
#guard crc (writeBE 3 0xf20183) == 0x319c27668164f1c6
-- PC04
#guard crc (writeBE 4 0x0faa0055) == 0x54c5d0f7667c1575
-- PC05
#guard crc (writeBE 4 0x00ff5511) == 0xa63822be7e0704e6
-- PC06
#guard crc (writeBE 9 0x332255aabbccddeeff) == 0x701eceb219a8e5d5
-- PC07
#guard crc (writeBE 3 0x926b55) == 0x5faa96a9b59f3e4e
-- PC08
#guard crc (writeBE 4 0xffffffff) == 0xffffffff00000000

-- CS01 · Common arithmetic only. The composition identifier is unspecified.
private def cs01 : Bytes :=
  writeBE 28 0x75b13ae9000000270001020304050102030405060708090a2d9201a6 ++
    writeBE 11 0x615b93c008011203616263
#guard verifySerialized .topic ⟨0x75b13ae9,[0x75b13ae9]⟩ cs01 == none
#guard cs01.take 24 ++ cs01.drop 32 ==
  (writeBE 28 0x75b13ae9000000270001020304050102030405060708090a08011203 ++
    writeBE 3 0x616263)

-- CS02 · Common arithmetic only. The composition identifier is unspecified.
private def cs02 : Bytes :=
  writeBE 28 0xd3bf92a1000000340001020304050102030405060708090a7bf89893 ++
    writeBE 24 0x0300000000000000000000003cbe5d0d82100ceb082a1007
#guard verifySerialized .response ⟨0xd3bf92a1,[0xd3bf92a1]⟩ cs02 == none
#guard cs02.take 40 ++ cs02.drop 48 ==
  (writeBE 28 0xd3bf92a1000000340001020304050102030405060708090a7bf89893 ++
    writeBE 16 0x030000000000000000000000082a1007)
#guard echoes ⟨0x7bf89893,sent,0⟩ cs02

-- CS03 · Common arithmetic only. The composition identifier is unspecified.
private def cs03 : Bytes :=
  writeBE 28 0xd3bf92a10000003b0001020304050102030405060708090a7bf89893 ++
    writeBE 28 0x03010003000000000000000088cd967a0c1cec650803120762616420 ++
    writeBE 3 0x617267
#guard verifySerialized .response ⟨0xd3bf92a1,[0xd3bf92a1]⟩ cs03 == none
#guard cs03.take 40 ++ cs03.drop 48 ==
  (writeBE 28 0xd3bf92a10000003b0001020304050102030405060708090a7bf89893 ++
    writeBE 23 0x0301000300000000000000000803120762616420617267)
#guard echoes ⟨0x7bf89893,sent,3⟩ cs03

-- CS04 · Common arithmetic only. The composition identifier is unspecified.
private def cs04 : Bytes :=
  writeBE 28 0xd3bf92a1000000300001020304050102030405060708090a7bf89893 ++
    writeBE 20 0x0302000a010000000000000050ac0b317ee14bbb
#guard verifySerialized .response ⟨0xd3bf92a1,[0xd3bf92a1]⟩ cs04 == none
#guard cs04.take 40 ++ cs04.drop 48 ==
  (writeBE 28 0xd3bf92a1000000300001020304050102030405060708090a7bf89893 ++
    writeBE 12 0x0302000a0100000000000000)
#guard echoes ⟨0x7bf89893,sent,10⟩ cs04

-- CS05 · Common arithmetic only. The composition identifier is unspecified.
private def cs05 : Bytes :=
  writeBE 28 0xd3bf92a1000000340001020304050102030405060708090a7bf89893 ++
    writeBE 24 0x0303000a0200000000000000cc36b08b05c08c6a0a026f6b
#guard verifySerialized .response ⟨0xd3bf92a1,[0xd3bf92a1]⟩ cs05 == none
#guard cs05.take 40 ++ cs05.drop 48 ==
  (writeBE 28 0xd3bf92a1000000340001020304050102030405060708090a7bf89893 ++
    writeBE 16 0x0303000a02000000000000000a026f6b)
#guard echoes ⟨0x7bf89893,sent,10⟩ cs05

open Native

private def sampleLayout (n : Nat) : Layout :=
  if n = 0 then .empty
  else if n = 16 ∨ n = 64 then
    .pair (.field "flag" 0 1 1 (.scalar .u8 1 1))
      (.field "time" 8 8 8 (.scalar .u64 1 8))
  else .scalar .u8 n n

-- Identifier 0xf003 is assigned to counted strings (inner 0xf001, grammar 1, version 1) without
-- detail, 0xf006 to counted-string responses with counted error detail and raw refusal detail,
-- and 0xf005 to the XCDR2 composition (inner 0xf004, grammar 3, version 2).
private def countedDesc : Rpc.Described := ⟨0xf001,1,1,none,none⟩
private def repliesDesc : Rpc.Described :=
  ⟨0xf001,1,1,some ⟨0xf001,1,1⟩,some ⟨0xf002,2,1⟩⟩
private def registry : Rpc.Deployment :=
  ⟨some 0xf0e2,[(0xf003,countedDesc),(0xf006,repliesDesc),(0xf005,⟨0xf004,3,2,none,none⟩)]⟩
private def trusted : Path := .direct ⟨some 2,2,true,2⟩

private def withLayout (n align : Nat) (layout : Layout) (spans : List Span) : Agreement :=
  let ident : Identity := ⟨"Sample",n,align,layout,"le64",true⟩
  ⟨"route",ident,ident,0xf0e2,some ⟨ident,0xf0e2,spans,"e2e-native-v1"⟩,1,
    registry,trusted,none,none⟩

private def agreement (n align : Nat) (spans : List Span) : Agreement :=
  let layout := if spans == [⟨0,n⟩] then Layout.scalar .u8 n n else sampleLayout n
  withLayout n align layout spans

private def mode : Nat → Mode
  | 1 => .ingress (table id01Key id01Src)
  | 4 => .ingress (table id02Key id02Src)
  | 2 => .ingress (table id04Key id04Src)
  | _ => .reply client tenure

private def frame (k : Nat) (a : Agreement) (status : Nat) (bs : Bytes) : Frame :=
  let src := if k = 3 then id06Src else if k = 2 then id04Src else id01Src
  let pkt : Rpc.Packet := ⟨bs,src,some (Int32.ofNat status),a.encoding,true⟩
  ⟨pkt,4096,bs.length,some ⟨a.expected,1,none⟩,1,bs.length,true, .owned⟩

private def at30 (m : Mode) (a : Agreement) (f : Frame) : Report :=
  assess m a f (some 30) (fun _ => true)

private def accepted (k : Nat) (a : Agreement) (status : Nat) (bs logical : Bytes)
    (expected : Shape) : Bool :=
  let m := mode k
  let h := header m
  let suffix := if expected.value then meaningful a h bs else []
  let r := at30 m a (frame k a status bs)
  r.outcome.toOption == some expected && bs.take (h - 8) ++ suffix == logical

private def corrupt (k : Nat) (a : Agreement) (status : Nat) (bs : Bytes) : Bool :=
  match (at30 (mode k) a (frame k a status bs)).outcome with
  | .error (.wire .corrupt) => true
  | _ => false

-- WV01 · Padded native topic; example inner ABI little endian
private def wv01 : Bytes :=
  writeBE 28 0x75b13ae9000000300001020304050102030405060708090a230f60b6 ++
    writeBE 20 0x7fe2c96511a1a2a3a4a5a6a70807060504030201
#guard accepted 1 (agreement 16 8 [⟨0,1⟩,⟨8,8⟩]) 0 wv01
  (writeBE 28 0x75b13ae9000000300001020304050102030405060708090a11080706 ++
    writeBE 5 0x0504030201) .topicValue

-- WV02 · Same meaningful bytes, different padding
private def wv02 : Bytes :=
  writeBE 28 0x75b13ae9000000300001020304050102030405060708090a230f60b6 ++
    writeBE 20 0x7fe2c96511b1b2b3b4b5b6b70807060504030201
#guard accepted 1 (agreement 16 8 [⟨0,1⟩,⟨8,8⟩]) 0 wv02
  (writeBE 28 0x75b13ae9000000300001020304050102030405060708090a11080706 ++
    writeBE 5 0x0504030201) .topicValue

-- WV03 · Protected native RPC request
private def wv03 : Bytes :=
  writeBE 28 0x7bf89893000000400001020304050102030405060708090a7bf89893 ++
    writeBE 28 0x0200000000000000000000009264b0d31df0718f11a1a2a3a4a5a6a7 ++
    writeBE 8 0x0807060504030201
#guard accepted 2 (agreement 16 8 [⟨0,1⟩,⟨8,8⟩]) 0 wv03
  (writeBE 28 0x7bf89893000000400001020304050102030405060708090a7bf89893 ++
    writeBE 21 0x020000000000000000000000110807060504030201) .requestValue

-- WV04 · Protected native Value response
private def wv04 : Bytes :=
  writeBE 28 0xd3bf92a1000000400001020304050102030405060708090a7bf89893 ++
    writeBE 28 0x0300000000000000000000002e048d09819b025d11a1a2a3a4a5a6a7 ++
    writeBE 8 0x0807060504030201
#guard accepted 3 (agreement 16 8 [⟨0,1⟩,⟨8,8⟩]) 0 wv04
  (writeBE 28 0xd3bf92a1000000400001020304050102030405060708090a7bf89893 ++
    writeBE 21 0x030000000000000000000000110807060504030201) .responseValue

-- WV05 · Protected Failed InvalidArgument response
private def wv05 : Bytes :=
  writeBE 28 0xd3bf92a1000000300001020304050102030405060708090a7bf89893 ++
    writeBE 20 0x030100030000000000000000f257ec4386b95f86
#guard accepted 3 (agreement 16 8 [⟨0,1⟩,⟨8,8⟩]) 3 wv05
  (writeBE 28 0xd3bf92a1000000300001020304050102030405060708090a7bf89893 ++
    writeBE 12 0x030100030000000000000000) .failed

-- WV06 · Application Aborted is Failed, not Control
private def wv06 : Bytes :=
  writeBE 28 0xd3bf92a1000000300001020304050102030405060708090a7bf89893 ++
    writeBE 20 0x0301000a000000000000000090ee8db1bc816582
#guard accepted 3 (agreement 16 8 [⟨0,1⟩,⟨8,8⟩]) 10 wv06
  (writeBE 28 0xd3bf92a1000000300001020304050102030405060708090a7bf89893 ++
    writeBE 12 0x0301000a0000000000000000) .failed

-- WV07 · Final stale Control response
private def wv07 : Bytes :=
  writeBE 28 0xd3bf92a1000000300001020304050102030405060708090a7bf89893 ++
    writeBE 20 0x0302000a010000000000000050ac0b317ee14bbb
#guard accepted 3 (agreement 16 8 [⟨0,1⟩,⟨8,8⟩]) 10 wv07
  (writeBE 28 0xd3bf92a1000000300001020304050102030405060708090a7bf89893 ++
    writeBE 12 0x0302000a0100000000000000) .finalControl

-- WV08 · Advisory repeat Control response
private def wv08 : Bytes :=
  writeBE 28 0xd3bf92a1000000300001020304050102030405060708090a7bf89893 ++
    writeBE 20 0x0303000a0200000000000000a41cebf065c46429
#guard accepted 3 (agreement 16 8 [⟨0,1⟩,⟨8,8⟩]) 10 wv08
  (writeBE 28 0xd3bf92a1000000300001020304050102030405060708090a7bf89893 ++
    writeBE 12 0x0303000a0200000000000000) .advisoryControl

-- WV09 · Zero-size Value with E=H
private def wv09 : Bytes :=
  writeBE 28 0xd3bf92a1000000300001020304050102030405060708090a7bf89893 ++
    writeBE 20 0x0300000000000000000000005749a2b8b6178e53
#guard accepted 3 (agreement 0 1 []) 0 wv09
  (writeBE 28 0xd3bf92a1000000300001020304050102030405060708090a7bf89893 ++
    writeBE 12 0x030000000000000000000000) .responseValue

-- WV10 · Zero-size Control with E=H
private def wv10 : Bytes :=
  writeBE 28 0xd3bf92a1000000300001020304050102030405060708090a7bf89893 ++
    writeBE 20 0x0302000a010000000000000050ac0b317ee14bbb
#guard accepted 3 (agreement 0 1 []) 10 wv10
  (writeBE 28 0xd3bf92a1000000300001020304050102030405060708090a7bf89893 ++
    writeBE 12 0x0302000a0100000000000000) .finalControl

-- WV11 · Zero-size Failed with E=H
private def wv11 : Bytes :=
  writeBE 28 0xd3bf92a1000000300001020304050102030405060708090a7bf89893 ++
    writeBE 20 0x030100030000000000000000f257ec4386b95f86
#guard accepted 3 (agreement 0 1 []) 3 wv11
  (writeBE 28 0xd3bf92a1000000300001020304050102030405060708090a7bf89893 ++
    writeBE 12 0x030100030000000000000000) .failed

-- WV12 · Over-aligned zero-size Value; gap H..I
private def wv12 : Bytes :=
  writeBE 28 0xd3bf92a1000000400001020304050102030405060708090a7bf89893 ++
    writeBE 28 0x030000000000000000000000e89036f7b10e88cd5a5a5a5a5a5a5a5a ++
    writeBE 8 0x5a5a5a5a5a5a5a5a
#guard accepted 3 (agreement 0 64 []) 0 wv12
  (writeBE 28 0xd3bf92a1000000400001020304050102030405060708090a7bf89893 ++
    writeBE 12 0x030000000000000000000000) .responseValue

-- WV13 · Same over-aligned zero-size Value, different initialized gap
private def wv13 : Bytes :=
  writeBE 28 0xd3bf92a1000000400001020304050102030405060708090a7bf89893 ++
    writeBE 28 0x030000000000000000000000e89036f7b10e88cda5a5a5a5a5a5a5a5 ++
    writeBE 8 0xa5a5a5a5a5a5a5a5
#guard accepted 3 (agreement 0 64 []) 0 wv13
  (writeBE 28 0xd3bf92a1000000400001020304050102030405060708090a7bf89893 ++
    writeBE 12 0x030000000000000000000000) .responseValue

-- WV14 · Header-only Control has no over-alignment gap
private def wv14 : Bytes :=
  writeBE 28 0xd3bf92a1000000300001020304050102030405060708090a7bf89893 ++
    writeBE 20 0x0302000a010000000000000050ac0b317ee14bbb
#guard accepted 3 (agreement 0 64 []) 10 wv14
  (writeBE 28 0xd3bf92a1000000300001020304050102030405060708090a7bf89893 ++
    writeBE 12 0x0302000a0100000000000000) .finalControl

-- WV15 · Over-aligned 64-byte native topic
private def wv15 : Bytes :=
  writeBE 28 0x75b13ae9000000800001020304050102030405060708090aa94fb180 ++
    writeBE 28 0xaf661cd13c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c ++
    writeBE 28 0x3c3c3c3c3c3c3c3c000102030405060708090a0b0c0d0e0f10111213 ++
    writeBE 28 0x1415161718191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f ++
    writeBE 16 0x303132333435363738393a3b3c3d3e3f
#guard accepted 1 (agreement 64 64 [⟨0,64⟩]) 0 wv15
  (writeBE 28 0x75b13ae9000000800001020304050102030405060708090a00010203 ++
    writeBE 28 0x0405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f ++
    writeBE 28 0x202122232425262728292a2b2c2d2e2f303132333435363738393a3b ++
    writeBE 4 0x3c3d3e3f) .topicValue

-- WV16 · Native maximum extent, contiguous meaningful value
private def wv16 : Bytes :=
  writeBE 28 0x75b13ae9000020000001020304050102030405060708090a4d9e94fe ++
    writeBE 4 0xb0a66eac ++
    (List.range 8160).map (BitVec.ofNat 8)
#guard accepted 1 (agreement 8160 1 [⟨0,8160⟩]) 0 wv16
  (writeBE 24 0x75b13ae9000020000001020304050102030405060708090a ++
    (List.range 8160).map (BitVec.ofNat 8)) .topicValue

-- WV17 · Advisory out_of_window Control response
private def wv17 : Bytes :=
  writeBE 28 0xd3bf92a1000000300001020304050102030405060708090a7bf89893 ++
    writeBE 20 0x0303000a03000000000000007ea27e5fa2433b69
#guard accepted 3 (agreement 16 8 [⟨0,1⟩,⟨8,8⟩]) 10 wv17
  (writeBE 28 0xd3bf92a1000000300001020304050102030405060708090a7bf89893 ++
    writeBE 12 0x0303000a0300000000000000) .advisoryControl

-- WV18 · Advisory below_floor Control response
private def wv18 : Bytes :=
  writeBE 28 0xd3bf92a1000000300001020304050102030405060708090a7bf89893 ++
    writeBE 20 0x0303000a0400000000000000ccf2676c05c58426
#guard accepted 3 (agreement 16 8 [⟨0,1⟩,⟨8,8⟩]) 10 wv18
  (writeBE 28 0xd3bf92a1000000300001020304050102030405060708090a7bf89893 ++
    writeBE 12 0x0303000a0400000000000000) .advisoryControl

-- WV19 · Advisory contended Control response
private def wv19 : Bytes :=
  writeBE 28 0xd3bf92a1000000300001020304050102030405060708090a7bf89893 ++
    writeBE 20 0x0303000a0500000000000000164cf2c3c242db66
#guard accepted 3 (agreement 16 8 [⟨0,1⟩,⟨8,8⟩]) 10 wv19
  (writeBE 28 0xd3bf92a1000000300001020304050102030405060708090a7bf89893 ++
    writeBE 12 0x0303000a0500000000000000) .advisoryControl

-- WV20 · Advisory retired Control response
private def wv20 : Bytes :=
  writeBE 28 0xd3bf92a1000000300001020304050102030405060708090a7bf89893 ++
    writeBE 20 0x0303000a0600000000000000eb57e31825c52423
#guard accepted 3 (agreement 16 8 [⟨0,1⟩,⟨8,8⟩]) 10 wv20
  (writeBE 28 0xd3bf92a1000000300001020304050102030405060708090a7bf89893 ++
    writeBE 12 0x0303000a0600000000000000) .advisoryControl

-- WV21 · Advisory older Control response
private def wv21 : Bytes :=
  writeBE 28 0xd3bf92a1000000300001020304050102030405060708090a7bf89893 ++
    writeBE 20 0x0303000a070000000000000031e976b7e2427b63
#guard accepted 3 (agreement 16 8 [⟨0,1⟩,⟨8,8⟩]) 10 wv21
  (writeBE 28 0xd3bf92a1000000300001020304050102030405060708090a7bf89893 ++
    writeBE 12 0x0303000a0700000000000000) .advisoryControl

-- WV22 · Native maximum method extent
private def wv22 : Bytes :=
  writeBE 28 0x7bf89893000020000001020304050102030405060708090a7bf89893 ++
    writeBE 20 0x020000000000000000000000b85456d01836f618 ++
    (List.range 8144).map (BitVec.ofNat 8)
#guard accepted 2 (agreement 8144 1 [⟨0,8144⟩]) 0 wv22
  (writeBE 28 0x7bf89893000020000001020304050102030405060708090a7bf89893 ++
    writeBE 12 0x020000000000000000000000 ++
    (List.range 8144).map (BitVec.ofNat 8)) .requestValue

-- WV23 · Native Notification
private def wv23 : Bytes :=
  writeBE 28 0x8540dbf5000000300001020304050102030405060708090a3cec1b7c ++
    writeBE 20 0x16d79a5311a1a2a3a4a5a6a70807060504030201
#guard accepted 4 (agreement 16 8 [⟨0,1⟩,⟨8,8⟩]) 0 wv23
  (writeBE 28 0x8540dbf5000000300001020304050102030405060708090a11080706 ++
    writeBE 5 0x0504030201) .topicValue

-- WV24 · Native maximum Value response extent
private def wv24 : Bytes :=
  writeBE 28 0xd3bf92a1000020000001020304050102030405060708090a7bf89893 ++
    writeBE 20 0x0300000000000000000000001483394c862a2210 ++
    (List.range 8144).map (BitVec.ofNat 8)
#guard accepted 3 (agreement 8144 1 [⟨0,8144⟩]) 0 wv24
  (writeBE 28 0xd3bf92a1000020000001020304050102030405060708090a7bf89893 ++
    writeBE 12 0x030000000000000000000000 ++
    (List.range 8144).map (BitVec.ofNat 8)) .responseValue

-- WV25 · Combined alignment gap and internal padding
private def wv25 : Bytes :=
  writeBE 28 0xd3bf92a1000000800001020304050102030405060708090a7bf89893 ++
    writeBE 28 0x030000000000000000000000aa31bec9a2aedfe45a5a5a5a5a5a5a5a ++
    writeBE 28 0x5a5a5a5a5a5a5a5a11a1a2a3a4a5a6a70807060504030201bbbbbbbb ++
    writeBE 28 0xbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb ++
    writeBE 16 0xbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb
#guard accepted 3 (agreement 64 64 [⟨0,1⟩,⟨8,8⟩]) 0 wv25
  (writeBE 28 0xd3bf92a1000000800001020304050102030405060708090a7bf89893 ++
    writeBE 21 0x030000000000000000000000110807060504030201) .responseValue

-- WV26 · Same meaningful bytes with changed gap and padding
private def wv26 : Bytes :=
  writeBE 28 0xd3bf92a1000000800001020304050102030405060708090a7bf89893 ++
    writeBE 28 0x030000000000000000000000aa31bec9a2aedfe4a5a5a5a5a5a5a5a5 ++
    writeBE 28 0xa5a5a5a5a5a5a5a511b1b2b3b4b5b6b70807060504030201cccccccc ++
    writeBE 28 0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccc ++
    writeBE 16 0xcccccccccccccccccccccccccccccccc
#guard accepted 3 (agreement 64 64 [⟨0,1⟩,⟨8,8⟩]) 0 wv26
  (writeBE 28 0xd3bf92a1000000800001020304050102030405060708090a7bf89893 ++
    writeBE 21 0x030000000000000000000000110807060504030201) .responseValue

-- WV27 · Counter high octet is not truncated
private def wv27 : Bytes :=
  writeBE 28 0x75b13ae9000000308000000000010102030405060708090a4419a2fa ++
    writeBE 20 0x6c35e7eb11a1a2a3a4a5a6a70807060504030201
#guard accepted 1 (agreement 16 8 [⟨0,1⟩,⟨8,8⟩]) 0 wv27
  (writeBE 28 0x75b13ae9000000308000000000010102030405060708090a11080706 ++
    writeBE 5 0x0504030201) .topicValue

-- NV01 · Failed cannot carry status Ok
private def nv01 : Bytes :=
  writeBE 28 0xd3bf92a1000000300001020304050102030405060708090a7bf89893 ++
    writeBE 20 0x0301000000000000000000005ee253a24ab55e84
#guard corrupt 3 (agreement 16 8 [⟨0,1⟩,⟨8,8⟩]) 3 nv01

-- NV02 · Control status must be Aborted
private def nv02 : Bytes :=
  writeBE 28 0xd3bf92a1000000300001020304050102030405060708090a7bf89893 ++
    writeBE 20 0x03020003010000000000000032156ac344d971bf
#guard corrupt 3 (agreement 16 8 [⟨0,1⟩,⟨8,8⟩]) 10 nv02

-- NV03 · Control kind must be nonzero
private def nv03 : Bytes :=
  writeBE 28 0xd3bf92a1000000300001020304050102030405060708090a7bf89893 ++
    writeBE 20 0x0302000a00000000000000008a129e9eb96614fb
#guard corrupt 3 (agreement 16 8 [⟨0,1⟩,⟨8,8⟩]) 10 nv03

-- NV04 · Control kind must be defined
private def nv04 : Bytes :=
  writeBE 28 0xd3bf92a1000000300001020304050102030405060708090a7bf89893 ++
    writeBE 20 0x0302000a080000000000000014848f4e396494ef
#guard corrupt 3 (agreement 16 8 [⟨0,1⟩,⟨8,8⟩]) 10 nv04

-- NV05 · Undefined result
private def nv05 : Bytes :=
  writeBE 28 0xd3bf92a1000000300001020304050102030405060708090a7bf89893 ++
    writeBE 20 0x030400030000000000000000dd53d9328890cc0d
#guard corrupt 3 (agreement 16 8 [⟨0,1⟩,⟨8,8⟩]) 3 nv05

-- NV06 · Undefined status
private def nv06 : Bytes :=
  writeBE 28 0xd3bf92a1000000300001020304050102030405060708090a7bf89893 ++
    writeBE 20 0x03010011000000000000000037252fa7f2c92b8e
#guard corrupt 3 (agreement 16 8 [⟨0,1⟩,⟨8,8⟩]) 3 nv06

-- NV07 · Nonzero reserved octet (offset 33)
private def nv07 : Bytes :=
  writeBE 28 0x7bf89893000000400001020304050102030405060708090a7bf89893 ++
    writeBE 28 0x02000000000100000000000072396444d7c94b6b11a1a2a3a4a5a6a7 ++
    writeBE 8 0x0807060504030201
#guard corrupt 2 (agreement 16 8 [⟨0,1⟩,⟨8,8⟩]) 0 nv07

-- NV08 · Request Source ID differs from Data ID
private def nv08 : Bytes :=
  writeBE 28 0x7bf89893000000400001020304050102030405060708090afff89893 ++
    writeBE 28 0x0200000000000000000000005972bf97d5f4f64a11a1a2a3a4a5a6a7 ++
    writeBE 8 0x0807060504030201
#guard corrupt 2 (agreement 16 8 [⟨0,1⟩,⟨8,8⟩]) 0 nv08

-- NV09 · Header length differs from physical extent
private def nv09 : Bytes :=
  writeBE 28 0x7bf89893000000410001020304050102030405060708090a7bf89893 ++
    writeBE 28 0x02000000000000000000000006c832e9a7eac0e011a1a2a3a4a5a6a7 ++
    writeBE 8 0x0807060504030201
#guard corrupt 2 (agreement 16 8 [⟨0,1⟩,⟨8,8⟩]) 0 nv09

-- NV10 · CRC mismatch
private def nv10 : Bytes :=
  writeBE 28 0x7bf89893000000400001020304050102030405060708090a7bf89893 ++
    writeBE 28 0x0200000000000000000000009264b0d31df0718e11a1a2a3a4a5a6a7 ++
    writeBE 8 0x0807060504030201
#guard corrupt 2 (agreement 16 8 [⟨0,1⟩,⟨8,8⟩]) 0 nv10

-- NV11 · Value pair in H-only extent where E exceeds H
private def nv11 : Bytes :=
  writeBE 28 0xd3bf92a1000000300001020304050102030405060708090a7bf89893 ++
    writeBE 20 0x0300000000000000000000005749a2b8b6178e53
#guard corrupt 3 (agreement 0 64 []) 10 nv11

-- NV12 · Failed pair in Value extent where E exceeds H
private def nv12 : Bytes :=
  writeBE 28 0xd3bf92a1000000400001020304050102030405060708090a7bf89893 ++
    writeBE 28 0x030100030000000000000000f83536797c39c62111a1a2a3a4a5a6a7 ++
    writeBE 8 0x0807060504030201
#guard corrupt 3 (agreement 16 8 [⟨0,1⟩,⟨8,8⟩]) 0 nv12

-- NV13 · Undefined message type on RPC request (offset 28)
private def nv13 : Bytes :=
  writeBE 28 0x7bf89893000000400001020304050102030405060708090a7bf89893 ++
    writeBE 28 0x040000000000000000000000218ea9b24b58f80711a1a2a3a4a5a6a7 ++
    writeBE 8 0x0807060504030201
#guard corrupt 2 (agreement 16 8 [⟨0,1⟩,⟨8,8⟩]) 0 nv13

-- NV14 · Wrong message type on RPC response (offset 28 carries RpcRequest=2)
private def nv14 : Bytes :=
  writeBE 28 0xd3bf92a1000000400001020304050102030405060708090a7bf89893 ++
    writeBE 28 0x020000000000000000000000971fec7f7dad346211a1a2a3a4a5a6a7 ++
    writeBE 8 0x0807060504030201
#guard corrupt 3 (agreement 16 8 [⟨0,1⟩,⟨8,8⟩]) 0 nv14

-- NV15 · Nonzero high status byte (offset 30, status 256 undefined)
private def nv15 : Bytes :=
  writeBE 28 0xd3bf92a1000000300001020304050102030405060708090a7bf89893 ++
    writeBE 20 0x0301010000000000000000000d05d2fa72313ab2
#guard corrupt 3 (agreement 16 8 [⟨0,1⟩,⟨8,8⟩]) 3 nv15

-- NV16 · Nonzero refusal-kind byte (offset 32) on ordinary Value response
private def nv16 : Bytes :=
  writeBE 28 0xd3bf92a1000000400001020304050102030405060708090a7bf89893 ++
    writeBE 28 0x03000000010000000000000003d92d7677fc212511a1a2a3a4a5a6a7 ++
    writeBE 8 0x0807060504030201
#guard corrupt 3 (agreement 16 8 [⟨0,1⟩,⟨8,8⟩]) 0 nv16

-- NV17 · Nonzero refusal-kind byte (offset 32) on ordinary Failed response
private def nv17 : Bytes :=
  writeBE 28 0xd3bf92a1000000300001020304050102030405060708090a7bf89893 ++
    writeBE 20 0x03010003010000000000000028e979ec413e00c6
#guard corrupt 3 (agreement 16 8 [⟨0,1⟩,⟨8,8⟩]) 3 nv17

-- NV18 · Nonzero refusal-kind byte (offset 32) on RPC request
private def nv18 : Bytes :=
  writeBE 28 0x7bf89893000000400001020304050102030405060708090a7bf89893 ++
    writeBE 28 0x020000000100000000000000bfb910aceb9752f711a1a2a3a4a5a6a7 ++
    writeBE 8 0x0807060504030201
#guard corrupt 2 (agreement 16 8 [⟨0,1⟩,⟨8,8⟩]) 0 nv18

-- NV19 · Nonzero reserved octet (offset 34)
private def nv19 : Bytes :=
  writeBE 28 0x7bf89893000000400001020304050102030405060708090a7bf89893 ++
    writeBE 28 0x0200000000000100000000006211547d43f5cc7011a1a2a3a4a5a6a7 ++
    writeBE 8 0x0807060504030201
#guard corrupt 2 (agreement 16 8 [⟨0,1⟩,⟨8,8⟩]) 0 nv19

-- NV20 · Nonzero reserved octet (offset 35)
private def nv20 : Bytes :=
  writeBE 28 0x7bf89893000000400001020304050102030405060708090a7bf89893 ++
    writeBE 28 0x0200000000000001000000009fbd04f715c78c1611a1a2a3a4a5a6a7 ++
    writeBE 8 0x0807060504030201
#guard corrupt 2 (agreement 16 8 [⟨0,1⟩,⟨8,8⟩]) 0 nv20

-- NV21 · Nonzero reserved octet (offset 36)
private def nv21 : Bytes :=
  writeBE 28 0x7bf89893000000400001020304050102030405060708090a7bf89893 ++
    writeBE 28 0x0200000000000000010000004fcd42adfd73022211a1a2a3a4a5a6a7 ++
    writeBE 8 0x0807060504030201
#guard corrupt 2 (agreement 16 8 [⟨0,1⟩,⟨8,8⟩]) 0 nv21

-- NV22 · Nonzero reserved octet (offset 37)
private def nv22 : Bytes :=
  writeBE 28 0x7bf89893000000400001020304050102030405060708090a7bf89893 ++
    writeBE 28 0x0200000000000000000100007e567f283e139cf211a1a2a3a4a5a6a7 ++
    writeBE 8 0x0807060504030201
#guard corrupt 2 (agreement 16 8 [⟨0,1⟩,⟨8,8⟩]) 0 nv22

-- NV23 · Nonzero reserved octet (offset 38)
private def nv23 : Bytes :=
  writeBE 28 0x7bf89893000000400001020304050102030405060708090a7bf89893 ++
    writeBE 28 0x0200000000000000000001009bcf41c9e152a15811a1a2a3a4a5a6a7 ++
    writeBE 8 0x0807060504030201
#guard corrupt 2 (agreement 16 8 [⟨0,1⟩,⟨8,8⟩]) 0 nv23

-- NV24 · Nonzero reserved octet (offset 39)
private def nv24 : Bytes :=
  writeBE 28 0x7bf89893000000400001020304050102030405060708090a7bf89893 ++
    writeBE 28 0x020000000000000000000001c183318b257415b911a1a2a3a4a5a6a7 ++
    writeBE 8 0x0807060504030201
#guard corrupt 2 (agreement 16 8 [⟨0,1⟩,⟨8,8⟩]) 0 nv24

-- NV25 · Advisory Control (result 3) with non-Aborted status (InvalidArgument)
private def nv25 : Bytes :=
  writeBE 28 0xd3bf92a1000000300001020304050102030405060708090a7bf89893 ++
    writeBE 20 0x030300030200000000000000c6a58a025ffc5e2d
#guard corrupt 3 (agreement 16 8 [⟨0,1⟩,⟨8,8⟩]) 10 nv25

-- NV26 · Ordinary success result (0) with non-Ok status (InvalidArgument)
private def nv26 : Bytes :=
  writeBE 28 0xd3bf92a1000000400001020304050102030405060708090a7bf89893 ++
    writeBE 28 0x03000003000000000000000010bf3b752918181c11a1a2a3a4a5a6a7 ++
    writeBE 8 0x0807060504030201
#guard corrupt 3 (agreement 16 8 [⟨0,1⟩,⟨8,8⟩]) 0 nv26

-- SB01
#guard setup (agreement 8161 1 [⟨0,8161⟩]) 32 ==
  some ⟨"route","Sample",.extent⟩
-- SB02
#guard setup (agreement 8145 1 [⟨0,8145⟩]) 48 ==
  some ⟨"route","Sample",.extent⟩
-- SB03 has one readable byte. Check the release independently of the earlier extent gate.
private def sparse (n : Nat) :=
  withLayout n 64 (.field "flag" 0 1 1 (.scalar .u8 1 1)) [⟨0,1⟩]

private def sparseCoverage (a : Agreement) : Bool :=
  match Native.flatten [] 0 a.expected.size a.expected.layout, a.release with
  | some leaves, some r =>
    a.expected == a.built && leaves == [⟨["flag"],.u8,⟨0,1⟩⟩] &&
      r.spans == [⟨0,1⟩] && Native.complete a r leaves
  | _, _ => false

#guard [8128,8192].all fun n =>
  (sparse n).expected.size == n && (sparse n).expected.alignment == 64 && sparseCoverage (sparse n)
#guard extent (sparse 8128) 48 == 8192 && setup (sparse 8128) 48 == none
#guard extent (sparse 8192) 48 == 8256 && setup (sparse 8192) 48 ==
  some ⟨"route","Sample",.extent⟩

-- NV11 selects header only. NV12 reaches writer validation before tuple rejection.
private def padded := agreement 16 8 [⟨0,1⟩,⟨8,8⟩]
private def sample := frame 1 padded 0 wv01
private def replyFrame := frame 3 padded 0 wv04
private def reason (m : Mode) (a : Agreement) (f : Frame) : Option Refusal :=
  match (at30 m a f).outcome with
  | .error why => some why
  | _ => none

#guard selectResponse 64 nv11 == some .headerOnly
#guard selectResponse 64 nv12 == some .value
#guard reason (mode 3) padded {(frame 3 padded 3 nv12) with writer := none} == some .writer
#guard reason (mode 3) padded {(frame 3 padded 0 wv05) with writer := none} == some .outerStatus
#guard reason (.reply {client with clientID := 0} tenure) padded replyFrame == some .misaddressed
#guard reason (mode 1) padded {sample with base := 1} == some .storage
#guard reason (mode 1) padded {sample with initialized := 1} == some .storage
#guard reason (mode 1) padded {sample with exclusive := false} == some .storage
#guard reason (mode 1) padded {sample with writer := some ⟨padded.expected,2,none⟩} == some .writer
#guard reason (mode 1) padded
  {sample with packet := {sample.packet with sender := id07Src, encoding := 0}} == some .membership
#guard matchesWriter padded ⟨padded.expected,1,some 33⟩
#guard !matchesWriter {padded with requiredHash := some 7} ⟨padded.expected,1,none⟩
#guard !matchesWriter {padded with requiredHash := some 7} ⟨padded.expected,1,some 8⟩
#guard !matchesWriter {padded with requiredHash := some 7}
  ⟨{padded.expected with abi := "be64"},1,some 7⟩
#guard !matchesWriter {padded with requiredHash := some 7}
  ⟨{padded.expected with layout := .empty},1,some 7⟩
#guard (setup {padded with
    release := padded.release.map
      (fun r => {r with profile := "other-e2e-native-v1"})} 48).map SetupIssue.cause ==
  some .spans
#guard setup {padded with release := none} 48 == some ⟨"route","Sample",.spans⟩
#guard setup {padded with encoding := 65535} 32 == some ⟨"route","Sample",.identifier⟩
#guard setup {padded with built := {padded.built with size := 1}} 32 ==
  some ⟨"route","Sample",.layout⟩
#guard (flatten [] 0 1 (.scalar .u64 1 1)).isNone
#guard (flatten [] 0 8 (.union (.scalar .u64 1 8) (.scalar .f64 1 8))).isSome
#guard (flatten [] 0 8 (.union (.scalar .u64 1 8) .empty)).isNone
#guard (flatten [] 0 8 (.pair (.scalar .u64 1 8) (.scalar .u64 1 8))).isNone
-- Present-empty, absent and invalid-address zero-size cases are separate: a present
-- empty value at a non-null aligned address passes; address zero, an absent payload and a
-- misaligned address are refused.
private def zeroAgr := agreement 0 1 []
private def zeroFrame := frame 1 zeroAgr 0 []
#guard (at30 .plain zeroAgr {zeroFrame with base := 64}).outcome.toOption == some .plainValue
#guard (at30 .plain zeroAgr {zeroFrame with base := 0}).outcome.toOption.isNone
private def absentZero :=
  {zeroFrame with base := 64, packet := {zeroFrame.packet with present := false}}
#guard (at30 .plain zeroAgr absentZero).outcome.toOption.isNone
private def misplaced := {frame 1 (agreement 0 8 []) 0 [] with base := 4}
#guard (at30 .plain (agreement 0 8 []) misplaced).outcome.toOption.isNone

-- End of the fixed-vector suite. The following scenarios vary admission and state.
-- Every view uses the current lease of the checked allocation.
private def loan := (borrow (mode 1) padded sample (.bounded ⟨30,some 30⟩ none)).loan
#guard loan.isSome
#guard (loan.bind fun (v,l) => readField v l ["time"] 0) == some ⟨.u64,0x0102030405060708⟩
#guard (loan.bind fun (v,l) => readField v l ["padding"] 0).isNone
#guard (loan.bind fun (v,l) => readField v (release l false) ["time"] 0).isNone
#guard (loan.bind fun (v,l) => readField v (release l true) ["time"] 0).isNone
private def secondLoan (base generation : Nat) :=
  (borrow (mode 1) padded {sample with base,generation} .idle).loan.map Prod.snd
#guard (secondLoan 8192 1).isSome && (secondLoan 4096 2).isSome
#guard (loan.bind fun (v,_) => (secondLoan 8192 1).bind (readField v · ["time"] 0)).isNone
#guard (loan.bind fun (v,_) => (secondLoan 4096 2).bind (readField v · ["time"] 0)).isNone
private def canBorrow (path : Path) :=
  (borrow (mode 1) {padded with path} sample .idle).loan.isSome
#guard !canBorrow (.direct ⟨none,2,false,2⟩)
#guard !canBorrow (.direct ⟨some 1,2,false,1⟩)
#guard !canBorrow (.direct ⟨some 1,2,true,2⟩)
#guard canBorrow (.direct ⟨some 3,2,false,1⟩)
#guard !canBorrow (.direct ⟨some 2,2,true,1⟩)
#guard canBorrow (.direct ⟨some 3,2,true,2⟩)
#guard !canBorrow (.copy 4096 48 true true) && !canBorrow (.copy 4104 48 true true)
#guard !canBorrow (.copy 4097 48 true true) && !canBorrow (.copy 8192 48 true false)
#guard !canBorrow (.copy 8192 48 false true)
#guard canBorrow (.copy 8192 48 true true)
private def bilateralCopy (service : Nat) :=
  {padded with path := .copy 8192 48 true true, copyService := some (2,service)}
#guard (borrow (mode 1) (bilateralCopy 2) sample .idle).loan.isSome
#guard setup (bilateralCopy 1) 32 == some ⟨"route","Sample",.path⟩
#guard (borrow (mode 1) (bilateralCopy 1) sample .idle).loan.isNone
#guard setup {padded with path := .copy 8192 48 true true} 48 ==
  some ⟨"route","Sample",.path⟩
#guard (borrow (mode 1) padded sample (.bounded ⟨30,some 31⟩ none)).loan.isNone

-- The claim and table updates are part of the transaction that granted the view.
private def timedLoan (limit now : Nat) :=
  borrow (.reply client tenure) padded replyFrame
    (.bounded ⟨12,some 12⟩ (some ⟨limit,some now⟩))
#guard (timedLoan 40 31).loan.isNone && (timedLoan 30 31).loan.isNone
#guard (timedLoan 30 30).loan.isSome
#guard (timedLoan 40 30).loan.isSome
#guard (timedLoan 40 31).report.client.any (!·.call.openCall)
#guard (timedLoan 30 30).loan.any fun (v,l) => (readField v l ["flag"] 0).isSome
#guard (timedLoan 30 30).report.client.map (·.call.openCall) == some false
#guard (timedLoan 30 30).report.client.bind Rpc.Update.timeout == none
#guard (timedLoan 40 31).report.client.bind Rpc.Update.timeout == some .deadline
#guard (borrow (mode 3) padded replyFrame .idle).loan.isNone
#guard (loan.bind fun (v,_) => v.report.update.map (·.stage)).isSome
#guard advance (.bounded ⟨12,some 12⟩ (some ⟨30,none⟩)) .accepted == .expired
#guard advance (.bounded ⟨12,some 12⟩ (some ⟨30,some 31⟩)) .accepted == .expired
#guard advance .idle .peerLoss == .reportedLoss
#guard advance .idle .wake == .pending
#guard advance .idle .cancel == .cancelled
-- A cancellation is too late after the deadline or with a failed clock read.
#guard advance (.bounded ⟨10,some 11⟩ none) .cancel == .expired
#guard advance (.bounded ⟨10,none⟩ none) .cancel == .expired
#guard advance (.bounded ⟨10,some 10⟩ none) .cancel == .cancelled
#guard settle .success (.bounded ⟨10,some 10⟩ none) .cancel == .success
-- The write partition is the layout's: 32 header bytes, one field byte, no padding.
private def oneByte := agreement 1 1 [⟨0,1⟩]
#guard (layoutPartition oneByte 32).map (·.fields) == some [32]
#guard (writeOnce (.granted .owned 3) oneByte 32 [7,0,8]).isNone
#guard (writeOnce (.granted .owned 33) oneByte 32 (List.replicate 33 0)).bind transmit ==
  some (.sent 1)
#guard (transmit (.initialized (.forwarding 1 8 true) [7] ⟨.value,[],[],[]⟩)).isNone
#guard transmit (.initialized .zeroCopy [7] ⟨.value,[],[],[]⟩) == some (.sent 0)
#guard (abandon .returned).isNone
#guard setup oneByte 16 == some ⟨"route","Sample",.header⟩ &&
  !(prepareRoute oneByte 16 .owned).isOk &&
  (writeOnce (.granted .owned 17) oneByte 16 (List.replicate 17 0)).isNone

-- The exact common bytes can be emitted on native Value, Failed and Control paths.
private def response (result : Nat) (status : UCode) (kind : Nat) : Reply :=
  ⟨0xd3bf92a1,0x7bf89893,sent,result,status,kind⟩
#guard (Native.emitReply padded (response 0 .ok 0) (some (wv04.drop 48))).toOption ==
  some (wv04.take 48 ++ Native.emitNative padded.expected (some (wv04.drop 48)))
#guard (Native.emitReply padded (response 1 .invalidArgument 0) none).toOption == some wv05
#guard (Native.emitReply padded (response 2 .aborted 1) none).toOption == some wv07
#guard (Native.emitReply padded (response 3 .aborted 2) none).toOption == some wv08
#guard (Native.emitReply padded (response 0 .ok 0) none).toOption.isNone
#guard (Native.emitReply padded (response 1 .ok 0) none).toOption.isNone
#guard (Native.emitValue padded ⟨0x75b13ae9,0x010203040506,0x0708090a,
  0x000102030406,true⟩ false (wv01.drop 32)).2.toOption ==
  some (wv01.take 32 ++ Native.emitNative padded.expected (some (wv01.drop 32)))

-- Counters are checked before narrowing and reservations are consumed once.
private def sender : Sender := ⟨0x7bf89893,0,8,0,false⟩
private def errorIs (r : Except SendError Sender) (why : SendError) :=
  match r with
  | .error cause => cause == why
  | _ => false
#guard errorIs (newSender 0 (2^48) 7) .start
#guard errorIs (newSender (2^32) 0 7) .dataID
#guard errorIs (newSender 0 0 (2^32)) .entropy
#guard errorIs (reserve {sender with busy := true}) .overlap
#guard errorIs (reserve {sender with next := 2^48}) .exhausted
#guard ((reserve {sender with next := 2^48 - 1}).toOption.map Sender.next) == some (2^48)
#guard (finish {sender with next := 7, busy := true} true none).1.next == 7

namespace SerializedCases
open Serialized
private def counted : Format := ⟨.counted,0xf001,1,true,true⟩
private def raw : Format := ⟨.raw,0xf002,1,false,false⟩
private def registryPolicy : DeploymentPolicy :=
  ⟨registry, [(0xf003, 20000), (0xf006, 20000), (0xf005, 56)], []⟩
private def composition : Composition Bytes :=
  ⟨bytesContractUpTo counted 19948,registry,0xf003,.request,20000,20000,none,none,registryPolicy⟩
private def replies : Composition Bytes :=
  { composition with
    kind := .response
    outer := 0xf006
    errorDetail := some counted
    controlDetail := some raw }
private def grant : Grant := ⟨6,8,[9,9,9,9,9,9]⟩
#guard (send counted grant [1,2] true).map Write.storage == some [2,0,0,0,1,2]
#guard (send counted grant [1,2,3] true).bind Write.failure == some .tooLarge
#guard (send counted grant [1] false).map Write.storage == some grant.storage
#guard (send {raw with encoding := 65535} grant [] true).isNone
#guard (send {raw with version := 2} grant [] true).isNone
#guard (read raw 0xf002 (some []) [7] false).map Read.value == some []
#guard (read raw 0xf002 none [7] false).isNone
#guard (read counted 0xf001 (some [1,0,0,0,7,8]) [9] true) ==
  some ⟨[9],some .invalidInput,false⟩
#guard (read counted 0xf001 (some [1,0,0,0,7]) [9] false) ==
  some ⟨[9],some .allocationFailed,false⟩
#guard Serialized.setup composition

-- Check both a forward and a late delivery with an invalid inner length.
private def arrival (c : Nat) (body : Bytes) : Replay.Arrival :=
  let lock := {sender with next := c + 1, busy := true}
  ⟨id04Src,(finish lock true (some body)).2.toOption.getD [],true,true⟩
private def failure {α : Type} : Except Rpc.Failure α → Option Rpc.Failure
  | .error why => some why
  | .ok _ => none

private def deliver (t : Replay.Table) (a : Replay.Arrival) :=
  receiveValue composition t a 0xf003 true true
private def first := deliver (table id04Key id04Src) (arrival 4 [1,0,0,0,7])
private def forward := deliver first.receipt.table (arrival 6 [8])
private def late := deliver forward.receipt.table (arrival 5 [])
private def duplicate := deliver late.receipt.table (arrival 5 [])

#guard first.readback.bind Except.toOption == some [7]
#guard forward.readback.bind failure == some .invalidInput
#guard (forward.receipt.table.cells 0x7bf89893).figures.pending == 1
#guard late.readback.bind failure == some .invalidInput
#guard (late.receipt.table.cells 0x7bf89893).figures.late == 1
#guard (late.receipt.table.cells 0x7bf89893).figures.pending == 0
#guard (duplicate.receipt.table.cells 0x7bf89893).figures.refused .duplicate == 1
#guard duplicate.readback.isNone
#guard (deliver first.receipt.table
  {(arrival 7 []) with sender := id07Src, onTime := false}).charge.map
    Rpc.Charge.count == some 1

-- Keep advisories distinct from later undeclared-source failures in the same tenure.
private def pkt (r : Reply) (body : Bytes) : Rpc.Packet :=
  let input := if r.result == 0 then Body.value body else .detail (some body)
  ⟨(Serialized.emitReply replies r input true).toOption.getD [],id06Src,
    some (Int32.ofNat r.status.toNat),0xf006,true⟩
private def rx (p : Rpc.Packet) (t : Nat := 29) (available : Bool := true) :=
  receiveReply client tenure replies p t available
private def advisory := pkt (response 3 .aborted 2) [99]
private def acceptedCall := rx advisory
private def missing := receiveReply acceptedCall.update.call tenure replies
  {advisory with sender := id07Src} 29 true
#guard acceptedCall.update.call.advisory == some 2
#guard missing.update.call.last == some .membership
#guard !missing.update.call.claimed && missing.update.call.openCall
-- At exactly D = 30 the still-pending call stays open; expiry is strictly after D.
#guard (Rpc.expire missing.update.call 30).timeout.isNone
#guard (Rpc.expire missing.update.call 31).timeout == some (.advisory 2)
#guard (Rpc.expire (Rpc.expire missing.update.call 31).call 31).timeout.isNone
#guard (receiveReply client {tenure with generation := 2} replies advisory 29 true).result.isNone
#guard !(rx (pkt (response 0 .ok 0) [1]) 30).update.call.openCall
#guard (rx {advisory with status := some 0}).update.call.last == some .outerStatus
#guard (rx {advisory with bytes := advisory.bytes ++ [1]}).update.call.last ==
  some (.wire .corrupt)
#guard (rx {advisory with present := false}).update.call.last == some .unprotected

end SerializedCases

namespace XcdrCases
open XCDR2

private def word : Field := {name := "count", kind := .u32}
private def flag : Field := {name := "valid", kind := .boolean}
private def code : Field := {name := "code", kind := .u16}
private def old : Schema := [word,flag]
private def extended : Schema := [word,flag,code]
private def oldBits : Value := [[13,12,11,10],[1]]
private def oldFrame : Bytes := [0,9,0,3,5,0,0,0,13,12,11,10,1,0,0,0]
private def newFrame : Bytes := [0,9,0,0,8,0,0,0,13,12,11,10,1,0,0xef,0xbe]
private def olderReader : Endpoint := ⟨old,[extended],16⟩
private def newerReader : Endpoint := ⟨extended,[old],16⟩
-- Worked examples in identity-versioning-and-examples.adoc, including a changed
-- DHEADER with the same total payload length and a genuine fieldless type.
#guard encode 8 [] [] == some [0,9,0,0,0,0,0,0]
#guard decode ⟨[],[],8⟩ [0,9,0,0,0,0,0,0] == some []
#guard encode 16 [{name := "wide", kind := .u64}] [writeLE 8 0x0102030405060708] ==
  some [0,9,0,0,8,0,0,0,8,7,6,5,4,3,2,1]
#guard encode 24 [{name := "tag", kind := .u8}, {code with dimensions := [2,3]}]
  [[1],[1,1,2,1,3,1,1,2,2,2,3,2]] ==
  some [0,9,0,2,14,0,0,0,1,0,1,1,2,1,3,1,1,2,2,2,3,2,0,0]
#guard encode 16 old oldBits == some oldFrame
#guard encode 16 extended (oldBits ++ [[0xef,0xbe]]) == some newFrame
#guard decode olderReader newFrame == some oldBits
#guard decode newerReader oldFrame == some (oldBits ++ [[0,0]])
#guard decode ⟨[word,flag,{code with defaultBits := some [1,2]}],[old],16⟩ oldFrame ==
  some (oldBits ++ [[1,2]])
#guard decode newerReader (((newFrame.set 2 255).set 3 252).set 13 170) ==
  some (oldBits ++ [[0xef,0xbe]])
#guard decode olderReader (oldFrame.set 15 255) == some oldBits

-- Refuse each malformed structural case and exercise the sixth check on skipped booleans.
#guard (decode olderReader []).isNone
#guard (decode olderReader (oldFrame.set 1 8)).isNone
#guard (decode olderReader (oldFrame.set 7 255)).isNone
#guard (decode olderReader ((oldFrame.set 3 2).take 15)).isNone
#guard (decode olderReader (oldFrame.set 3 0 ++ [1,2,3,4])).isNone
#guard (decode olderReader [0,9,0,0,4,0,0,0,13,12,11,10]).isNone
#guard (decode olderReader (oldFrame.set 12 2)).isNone
#guard (decode ⟨[word],[old],16⟩ (oldFrame.set 12 2)).isNone
#guard (decode ⟨[word],[[word,{flag with dimensions := [2]}]],16⟩
  [0,9,0,2,6,0,0,0,13,12,11,10,1,2,0,0]).isNone
#guard (encode 16 old [[0,0,0,0],[2]]).isNone
#guard !ready ⟨old,[[word,flag,{code with mandatory := true}]],16⟩
#guard !ready ⟨old,[extended,[word,flag,{code with kind := .i16}]],16⟩
#guard !ready ⟨old,[],15⟩
#guard !compatible [] [word]
#guard !compatible [{code with dimensions := [2,3]}] [{code with dimensions := [3,2]}]
#guard !validSchema 100 [{flag with dimensions := [0]}]
#guard !validSchema 100 [code,code]
#guard maxInput newerReader == 16
#guard (extract 8 1 [⟨"a",.u8,[],false,none⟩,code] [3,0,5,4]) == [[3]]
#guard ordinal (.axis (⟨1,by decide⟩ : Fin 2) (.axis (⟨2,by decide⟩ : Fin 3) .scalar)) == 5
#guard flatten (k := .f32) (ds := []) (fun _ => ⟨0x80000000,by simp⟩) == [0,0,0,128]
#guard flatten (k := .f32) (ds := []) (fun _ => ⟨0x7fc00011,by simp⟩) == [17,0,192,127]
#guard signed (k := .i8) ⟨0xff,by simp⟩ == -1
end XcdrCases

-- WV25 and WV26 cover 49 of 128 bytes, excluding the alignment gap and struct padding.
#guard crc (wv25.take 40 ++ meaningful (agreement 64 64 [⟨0,1⟩,⟨8,8⟩]) 48 wv25) ==
  0xaa31bec9a2aedfe4
#guard crc (wv26.take 40 ++ meaningful (agreement 64 64 [⟨0,1⟩,⟨8,8⟩]) 48 wv26) ==
  0xaa31bec9a2aedfe4
#guard [wv25,wv26].all fun bs =>
  bs.length == 128 && (meaningful (agreement 64 64 [⟨0,1⟩,⟨8,8⟩]) 48 bs).length == 9
private def nativeResult (f : Frame) := Native.receiveReply client tenure padded f 30
#guard (nativeResult (frame 3 padded 10 wv08)).completion == some (.advisory 2)
#guard (nativeResult (frame 3 padded 10 wv07)).completion == some (.finalRejection 1)
#guard (nativeResult (frame 3 padded 3 wv05)).completion == some (.ordinary .invalidArgument none)
#guard (nativeResult replyFrame).completion == some (.value .responseValue)
#guard (let r := Native.timedReply client tenure padded replyFrame none (fun _ => true)
        r.charge.isNone && r.client.any fun u => !u.call.openCall && u.timeout == some .deadline)
#guard (Native.receiveReply client tenure padded replyFrame 31).charge ==
  some (Rpc.debit id06Key .ttl)
#guard (Native.receiveReply client tenure padded
  {replyFrame with packet := {replyFrame.packet with sender := id07Src}} 31).gates ==
    [.membership]

-- Strict and non-strict server decisions, separately from the numerical shape table.
private def strict := {policy .request with strict := true, increasing := true}
private def slot : Replay.Slot :=
  {state := .synced ⟨8,Replay.start 100,8,some 7⟩, first := some 7, retiredHigh := some 4}
#guard Rpc.answer Rpc.undeliverable strict slot ⟨5,7⟩ .retired == .control true 6
#guard Rpc.answer Rpc.undeliverable strict slot ⟨4,7⟩ .retired == .control false 6
#guard Rpc.answer Rpc.undeliverable strict slot ⟨5,6⟩ .older == .control false 7
#guard Rpc.answer Rpc.undeliverable strict {slot with state := .synced ⟨8,Replay.start 100,8,none⟩}
  ⟨5,6⟩ .older == .control true 7
#guard Rpc.answer Rpc.undeliverable strict slot ⟨0,8⟩ (.early .undeclaredID) == .invalidArgument
#guard Rpc.answer Rpc.undeliverable strict slot ⟨0,8⟩ (.early .identityMismatch) == .silent
#guard Rpc.answer Rpc.undeliverable (policy .request) slot ⟨0,9⟩ .stale == .control true 1
#guard Rpc.answer Rpc.undeliverable (policy .request) slot ⟨0,7⟩ .stale == .control false 1
#guard Rpc.answer (fun _ _ _ _ => true) strict slot ⟨100,8⟩ .duplicate == .control false 2
#guard (Replay.configure (some 0)).isNone && (Replay.configure (some 256)).isNone
#guard (Replay.configure (some 255)).isSome
#guard !Replay.eligible {strict with route := .topic}
#guard (Replay.wireTrace strict 7 .init [2^48]).isNone
#guard (Replay.wireTrace strict (2^80) .init [1]).isNone
#guard (Replay.wireTrace (policy .request) 9 slot.state [1,0,2,3]).map Prod.fst ==
  some [some .stale,some .stale,some .stale,none]
#guard (Replay.judge .request (Replay.start 1) (2^48 - 1)).lost == 2^48 - 66
#guard (Replay.judge .topic (Replay.slide (Replay.start 1) 65) 2).refusal == some .lateTopic
#guard Replay.sat (2^48) == 2^32 - 1


-- Boundary checks with independently varied setup, timing, storage and byte inputs.
-- Named setup diagnostics include the affected source, even for a missing receiver declaration.
private def problem (p : Plan) : Option Issue :=
  match enable p with
  | .error why => some why
  | .ok _ => none

private def emptyPlan := plan id01Key id07Src
private def named : Configured := .name "publisher.example"
-- Empty sender lists still require receiver agreement on an empty-authority fixed sink.
#guard [id04Key,id02Key].all fun k =>
  let key := {k with sink := k.sink.map fun s => {s with authority := ""}}
  (enable ⟨key,[],.unconfigured⟩).isOk &&
    problem ⟨key,[],named⟩ == some ⟨key,"receiver",none,.authorityMismatch,[]⟩
#guard (problem emptyPlan).isNone
#guard problem {emptyPlan with configured := named} ==
  some ⟨id01Key,"receiver",some id07Src,.authorityMismatch,[id07Src]⟩
#guard problem {emptyPlan with senders := [⟨"peer",id07Src,id01Key,named⟩]} ==
  some ⟨id01Key,"peer",some id07Src,.authorityMismatch,[id07Src]⟩
#guard problem {emptyPlan with senders := [relation "peer" id07Key id07Src]} ==
  some ⟨id01Key,"peer",some id07Src,.localityConflict,[id07Src]⟩
#guard (problem {emptyPlan with key := {id01Key with locality := .missing}}).bind
  Issue.sender == some id07Src
#guard (problem {emptyPlan with key := {id01Key with locality := .missing}}).map
  Issue.problem == some .missingLocality
#guard (problem {emptyPlan with key := {id01Key with locality := .named ""}}).map
  Issue.problem == some .invalidLocality
#guard problem ⟨id23Key,[relation "A" id23Key id23Src,relation "B" id24Key id24Src],
  .unconfigured⟩ == some ⟨id23Key,"B",some id24Src,.collision,[id24Src]⟩
-- The four configured/declared pairs, plus malformed configuration and declaration.
#guard (authorityAgreement .unconfigured .explicitNone).toOption == some true
#guard (authorityAgreement (.name "local.example") (.named "local.example")).toOption ==
  some true
#guard (authorityAgreement .unconfigured (.named "local.example")).toOption == some false
#guard (authorityAgreement (.name "local.example") .explicitNone).toOption == some false
private def agreementError (c : Configured) (d : Locality) : Option Problem :=
  match authorityAgreement c d with
  | .error e => some e
  | .ok _ => none
#guard agreementError (.name "") .explicitNone == some .invalidConfiguration
#guard agreementError (.name "Bad Name") (.named "local.example") == some .invalidConfiguration
#guard agreementError .unconfigured .missing == some .missingLocality
#guard (problem {(plan id01Key id01Src) with configured := named}).isNone

namespace Diagnostics
open Replay

private def record (x : Slot) (s : Stamp) :=
  account x s (dispatch (policy .request) x.state s)
private def run (c : Nat) (xs : List Nat) :=
  (xs.map (fun n => Stamp.mk n 9)).foldl record (record {} ⟨c,8⟩)

-- The two equalities in the audit now fail for the intended diagnostic reason.
private def repeated := run 4 [0,0,2,3]
private def complete := run 4 [1,0,2,3]
#guard repeated.state == complete.state
#guard repeated.figures.join == some ⟨4,8⟩
#guard (run 5 [0,0,2,3]).figures.join == some ⟨5,8⟩
#guard repeated.figures.neverArrived == some (.exact 1)
#guard complete.figures.neverArrived == some (.exact 0)
#guard (run 0 [1,1,3,5]).figures.notDelivered == .exact 5
#guard (run 0 [1,1,3,5]).figures.neverArrived == some (.exact 3)
#guard (run 0 [0,0,4,4,5]).figures.neverArrived == some (.exact 3)
#guard readingAt (some (2^32 - 1)) (2^32 - 1) == .saturated
#guard readingAt none (2^32 - 1) == .exact (2^32 - 1)
#guard accumulateAt (some (2^32 - 1)) (.exact (2^32 - 2)) (.exact 3) == .saturated
#guard accumulateAt none .unknown (.exact 0) == .unknown
-- A join at 4 and an immediate restart at 3 change neither adoption figure.
private def restarted :=
  let q : Policy := {policy .request with increasing := true}
  let x := account {} ⟨4,1⟩ (dispatch q .init ⟨4,1⟩)
  account x ⟨3,2⟩ (dispatch q x.state ⟨3,2⟩)
#guard (record {} ⟨4,8⟩).figures.notDelivered == .exact 0
#guard (record {} ⟨4,8⟩).figures.neverArrived.isNone
#guard (record {} ⟨4,8⟩).figures.join == some ⟨4,8⟩
#guard restarted.figures.restarts == 1 && restarted.figures.resyncs == 0
#guard restarted.figures.notDelivered == .exact 0 &&
  restarted.figures.cumulative.reading == .exact 0

-- A lost sole observation versus a redundant duplicate during contention.
private def loser (n : Nat) :=
  let x := run 0 [1,3]
  let t := table id04Key id04Src
  let held := put t 0x7bf89893 {x with held := some ⟨5,9⟩}
  let after := (transact held 0x7bf89893 ⟨n,9⟩).table
  ((commit after 0x7bf89893).map (fun r => r.table.cells 0x7bf89893)).getD {}
#guard (loser 1).figures.neverArrived == some (.exact 3)
#guard (loser 2).figures.neverArrived == some .unknown
#guard (loser 2).figures.refused .contended == 1 && (loser 2).state == (loser 1).state
private def next := [0,1,2].foldl (fun x n => record x ⟨n,10⟩) (loser 2)
#guard next.figures.neverArrived == some (.exact 0) && next.figures.cumulative.reading == .unknown
private def evictedRun :=
  [⟨0,8⟩,⟨1,9⟩,⟨3,9⟩,⟨5,9⟩].foldl record {evidence := {budget := 1}}
#guard evictedRun.figures.neverArrived == some .unknown
#guard evictedRun.figures.resyncs == 1 && evictedRun.figures.lost == 0
#guard evictedRun.evidence.seen.length == 1 && evictedRun.evidence.overflow

-- SS11, after the retry at 6 and delivery of every counter from 7 through 69.
private def atSix := record (record {} ⟨4,8⟩) ⟨6,8⟩
private def at68 := (List.range' 7 62).foldl (fun x n => record x ⟨n,8⟩) atSix
#guard atSix.figures.gaps == 1 && atSix.figures.pending == 1 && atSix.figures.lost == 0
#guard at68.figures.pending == 1 && at68.figures.lost == 0
#guard (record at68 ⟨69,8⟩).figures.lost == 1 && (record at68 ⟨69,8⟩).figures.pending == 0

end Diagnostics

-- Keep the declared client's policy fixed. The default elsewhere is deliberately wrong.
private def nonuniform : Replay.Table :=
  {plan := plan id04Key id04Src,
    policy := fun i => policy (if i = 0x7bf89893 then .request else .topic)}
private def asB (bs : Bytes) :=
  let f := frame 2 padded 0 bs
  {f with packet := {f.packet with sender := id05Src}}
private def bSender : Sender := {sender with dataID := 0x3929f5ee, busy := true, next := 1}
private def bFrame := (Native.emitValue padded bSender true (wv03.drop 48)).2.toOption.getD []
#guard reason (.ingress nonuniform) padded (asB nv10) == some (.wire .corrupt)
#guard reason (.ingress nonuniform) padded (asB bFrame) == some (.wire .undeclaredID)
#guard reason (.ingress nonuniform) padded (asB wv03) == some (.wire .identityMismatch)

-- Isolate echo failures using new headers and valid CRCs on both compositions.
private def good := response 0 .ok 0
-- Length has its own refusal. All seven field names are checked before narrowing.
private def headerError (r : Reply) (n : Nat := 48) : Option SendError :=
  match replyHeader r n with
  | .ok _ => none
  | .error why => some why

#guard (replyHeader good (2^32 - 1)).isOk && headerError good (2^32) == some .extent
#guard headerError {good with server := 2^32} == some (.fieldOutOfRange .serverDataID)
#guard headerError {good with client := 2^32} == some (.fieldOutOfRange .clientSourceID)
#guard headerError {good with sent := ⟨2^48,0⟩} == some (.fieldOutOfRange .counter)
#guard headerError {good with sent := ⟨0,2^80⟩} == some (.fieldOutOfRange .incarnation)
#guard headerError {good with result := 4} == some (.fieldOutOfRange .result)
#guard headerError {good with status := .aborted} == some (.fieldOutOfRange .status)
#guard headerError {good with refusal := 1} == some (.fieldOutOfRange .refusalKind)

private def address := {good with client := 0}
private def stale := {good with sent := {sent with incarnation := 0}}
private def wrong := {good with sent := {sent with counter := 0}}
private def multiple := {good with client := 0, sent := ⟨0,0⟩}
private def echoCases : List (Reply × Rpc.Failure) :=
  [(address,.misaddressed),(stale,.stale),(wrong,.wrongCall),(multiple,.misaddressed),
    ({good with sent := ⟨0,0⟩},.stale)]

private def retained (u : Rpc.Update) (why : Rpc.Failure) :=
  u.call.last == some why && u.call.openCall && !u.call.claimed &&
    (Rpc.expire u.call 31).timeout == some (.refusal why)
private def nativeEcho (r : Reply) :=
  let bs := (Native.emitReply padded r (some (wv04.drop 48))).toOption.getD []
  nativeResult (frame 3 padded 0 bs)
#guard echoCases.all fun (r,why) =>
  (nativeEcho r).client.any (retained · why) &&
    (nativeEcho r).charge == some (Rpc.debit id06Key why)
#guard (nativeResult (frame 3 padded 10 wv08)).client.any (·.call.openCall)
#guard (nativeResult (frame 3 padded 10 wv07)).client.any (!·.call.openCall)
#guard (nativeResult (frame 3 padded 10 wv06)).completion == some (.ordinary .aborted none)
#guard (borrow (mode 3) padded (frame 3 padded 10 wv08)
  (.bounded ⟨1,some 1⟩ (some ⟨30,some 30⟩))).loan.isNone

-- Covered payload and stored CRC faults both produce a single named E2E debit.
#guard (at30 (mode 2) padded (frame 2 padded 0 nv10)).charge ==
  some (Rpc.debit id04Key (.wire .corrupt))
#guard (at30 (mode 2) padded (frame 2 padded 0 (wv03.set 48 0xff))).charge ==
  some (Rpc.debit id04Key (.wire .corrupt))
#guard (at30 (mode 2) padded (frame 2 padded 0 (wv03.set 49 0xff))).charge.isNone

-- Exercise missing protection on all four route kinds plus empty protected payloads.
private def nativeAdmission (k : Nat) (pkt : Rpc.Packet) (onTime : Bool) :=
  let f := frame k padded 0 pkt.bytes
  (assess (mode k) padded {f with packet := pkt} (some 30) (fun _ => onTime)).charge
private def routes : List (Nat × RouteKey × RawSource) :=
  [(1,id01Key,id01Src),(4,id02Key,id02Src),(2,id04Key,id04Src),(3,id06Key,id06Src)]
#guard routes.all fun (k,key,src) =>
  let p : Rpc.Packet := ⟨[],src,some 0,padded.encoding,true⟩
  nativeAdmission k {p with present := false} true == some (Rpc.debit key .unprotected) &&
  nativeAdmission k {p with encoding := 0} true == some (Rpc.debit key .unprotected) &&
  nativeAdmission k p true == some (Rpc.debit key .nativeShape) &&
  nativeAdmission k {p with present := false} false ==
    some (Rpc.debit key (if k == 3 then .operation else .ttl)) &&
  nativeAdmission k {p with sender := id07Src, present := false} false ==
    some (Rpc.debit key .membership)
#guard (nativeResult (frame 3 padded 0 [])).client.any (retained · .nativeShape)

namespace SerializedCases
open Serialized

-- A raw, present empty detail is distinct from a header-only answer.
private def emptyRowsDep : Rpc.Deployment :=
  ⟨some 0xf0e2,[(0xf006, ⟨0xf002,2,1,some ⟨0xf002,2,1⟩,some ⟨0xf002,2,1⟩⟩)]⟩
private def emptyRows : Composition Bytes :=
  {replies with inner := bytesContract raw, errorDetail := some raw
                deployment := emptyRowsDep, policy := ⟨emptyRowsDep, [(0xf006, 20000)], []⟩}
private def emptyResult (r : Reply) :=
  let body := if r.result == 0 then Body.value [] else .detail (some [])
  let bs := (Serialized.emitReply emptyRows r body true).toOption.getD []
  let p : Rpc.Packet := ⟨bs,id06Src,some (Int32.ofNat r.status.toNat),0xf006,true⟩
  receiveReply client tenure emptyRows p 30 true
private def outcomeOf (r : Reply) := (emptyResult r).result.bind Except.toOption
#guard outcomeOf good == some (.value [])
#guard outcomeOf (response 1 .invalidArgument 0) == some (.ordinary .invalidArgument (some []))
#guard outcomeOf (response 2 .aborted 1) == some (.finalRejection 1)
#guard outcomeOf (response 2 .aborted 6) == some (.finalRejection 6)
#guard ((outcomeOf (response 2 .aborted 6)).bind Rpc.Outcome.completionStatus) == some .aborted
#guard outcomeOf (response 3 .aborted 2) == some (.advisory 2)
#guard ((outcomeOf (response 3 .aborted 2)).bind Rpc.Outcome.application).isNone
#guard (emptyResult (response 3 .aborted 2)).update.call.openCall
#guard [good,response 1 .invalidArgument 0,response 2 .aborted 1].all fun r =>
  !(emptyResult r).update.call.openCall && (emptyResult r).update.timeout.isNone
#guard echoCases.all fun (r,why) =>
  retained (rx (pkt r [])).update why && (rx (pkt r [])).charge == some (Rpc.debit id06Key why)
#guard (rx {(pkt multiple []) with status := some 3}).update.call.last ==
  some .misaddressed
#guard (rx {advisory with bytes := []}).charge == some (Rpc.debit id06Key (.wire .corrupt))
#guard (rx {advisory with encoding := 0}).charge == some (Rpc.debit id06Key .unprotected)
#guard (rx {advisory with present := false}).charge == some (Rpc.debit id06Key .unprotected)
#guard (rx {advisory with present := false} 31).charge == some (Rpc.debit id06Key .ttl)
#guard (rx {advisory with sender := id07Src, present := false} 31).gates == [.membership]
#guard (rx advisory 31).update.timeout == some .deadline
#guard (let r := receiveReplyClocked client tenure replies advisory ⟨none,none,none,true⟩ true
        r.charge.isNone && !r.update.call.openCall && r.update.timeout == some .deadline)

#guard (routes.filter (fun r => r.1 != 3)).all fun (_,key,src) =>
  let d := {composition with kind := Replay.incoming key}
  let t := table key src
  let a : Replay.Arrival := ⟨src,[],true,true⟩
  let test := fun x id b => (receiveValue d t x id b true).charge
  test a 0xf003 false == some (Rpc.debit key .unprotected) &&
  test a 0 true == some (Rpc.debit key .unprotected) &&
  test a 0xf003 true == some (Rpc.debit key (.wire .corrupt)) &&
  test {a with onTime := false} 0 false == some (Rpc.debit key .ttl) &&
  test {a with sender := id07Src, onTime := false} 0 false ==
    some (Rpc.debit key .membership)

private def asClientB (bs : Bytes) :=
  (deliver nonuniform ⟨id05Src,bs,true,true⟩).charge.map Rpc.Charge.cause
#guard asClientB [] == some (.wire .corrupt)
#guard asClientB ((finish bSender true (some [])).2.toOption.getD []) ==
  some (.wire .undeclaredID)
#guard asClientB (arrival 4 []).payload == some (.wire .identityMismatch)

/-- Re-register a composition's own `P_max` in its deployment policy. -/
private def ceil {α : Type} (d : Composition α) (n : Nat) : Composition α :=
  let ceilings := d.policy.ceilings.map fun p => if p.1 = d.outer then (p.1, n) else p
  {d with maxExtent := n, policy := {d.policy with ceilings}}

-- Isolate registry faults. The operational policy always describes the tested deployment.
private def singleton : Rpc.Deployment := ⟨none,[(0xf003,countedDesc)]⟩
private def conflict : Rpc.Deployment := {singleton with native := some 0xf003}
private def registered (dep : Rpc.Deployment) : Composition Bytes :=
  {composition with deployment := dep, policy := ⟨dep,[(0xf003,20000)],[]⟩}

private def setupCause : Except SetupError Unit → Option SetupError
  | .error why => some why
  | .ok _ => none

private def registryRefused (dep : Rpc.Deployment) : Bool :=
  let d := registered dep
  setupCause (structuralCheck d) == some .deploymentInvalid &&
    setupCause (setupCheck d) == some .deploymentInvalid

#guard Serialized.setup (registered singleton)
#guard registryRefused conflict
-- Starting from two valid bindings, change only the second identifier or description.
#guard Serialized.setup (registered ⟨none,[(0xf003,countedDesc),(0xf006,repliesDesc)]⟩)
#guard registryRefused ⟨none,[(0xf003,countedDesc),(0xf003,repliesDesc)]⟩
#guard registryRefused ⟨none,[(0xf003,countedDesc),(0xf006,countedDesc)]⟩
#guard registryRefused ⟨none,[(0xf003,countedDesc),(0xf003,countedDesc)]⟩
#guard setupCause (structuralCheck {composition with outer := 0xf001}) == some .unassignedOuter
#guard setupCause (setupCheck {composition with inner := bytesContract raw}) ==
  some .unassignedOuter

-- Hold the native assignment and release fixed. Only the serialized entry collides.
private def nativeOnly : Agreement :=
  {padded with
    encoding := 0xf003
    deployment := ⟨some 0xf003,[]⟩
    release := padded.release.map fun r => {r with encoding := 0xf003}}
#guard Native.setup nativeOnly 48 == none
#guard Native.setup {nativeOnly with deployment := conflict} 48 ==
  some ⟨"route","Sample",.identifier⟩

-- A finite counted grammar still overflows the header. The route limits the value size.
#guard (bytesContract counted).sizeClass == .bounded (4 + (2^32 - 1))
#guard (bytesContract raw).sizeClass == .unbounded
#guard composition.declaredMaxLength == some 20000
#guard setupCause (structuralCheck {composition with inner := bytesContract counted}) ==
  some .lengthFieldOverflow
#guard reservation composition == 20000
#guard reservation {composition with routeBound := 100} == 100
-- A minimum-only writer fits exactly 52 bytes. At the cap the bad CRC reaches integrity.
#guard (receiveValue (ceil {composition with inner := bytesContractUpTo counted 0} 52) nonuniform
  ⟨id04Src,List.replicate 53 0,true,true⟩ 0xf003 true true).receipt.stage == .encoding
#guard (receiveValue (ceil {composition with inner := bytesContractUpTo counted 0} 52) nonuniform
  ⟨id04Src,List.replicate 52 0,true,true⟩ 0xf003 true true).receipt.stage == .integrity .corrupt
#guard !Serialized.setup (ceil composition 0)
#guard !Serialized.setup (ceil {composition with inner := bytesContractUpTo counted 0} 51)
#guard Serialized.setup (ceil {composition with inner := bytesContractUpTo counted 0} 52)
#guard (let d := ceil {composition with inner := bytesContractUpTo counted 0} 52
        let a := arrival 4 [0,0,0,0]
        a.payload.length == 52 &&
          (receiveValue d nonuniform a 0xf003 true true).readback.bind Except.toOption == some [])
-- The checked receive tests the inner input bound before its decoder on a committed frame. With
-- no read heap an entered decoder reports `.allocationFailed`, as the held `receiveValue` does;
-- over the bound the decoder is not entered and the frame is `.invalidInput`, charged once.
#guard (let d := ceil {composition with inner := {bytesContractUpTo counted 0 with
          maxInput := some 4}} 52
        let a := arrival 4 [0,0,0,0]
        a.payload.length == 52 && d.branchMax d.inner.effectiveMaxInput == 52 &&
          (receiveValueChecked d nonuniform a 0xf003 true false).readback.bind failure ==
            some .allocationFailed)
#guard (let d := ceil {composition with inner := {bytesContractUpTo counted 0 with
          maxInput := some 3}} 52
        let a := arrival 4 [0,0,0,0]
        let v := receiveValueChecked d nonuniform a 0xf003 true false
        d.branchMax d.inner.effectiveMaxInput == 51 &&
          (receiveValue d nonuniform a 0xf003 true false).readback.bind failure ==
            some .allocationFailed &&
          v.readback.bind failure == some .invalidInput &&
          v.charge.map Rpc.Charge.cause == some .invalidInput &&
          v.receipt.stage == (receiveValue d nonuniform a 0xf003 true false).receipt.stage)
#guard !Serialized.setup {composition with routeBound := 51}
#guard Serialized.setup (ceil {emptyRows with kind := .topic} 32)
#guard !Serialized.setup (ceil {emptyRows with kind := .response} 32)
#guard (sendProtected (ceil composition 2) sender [] true).1 == sender

private def sendCause {α : Type} : Except SendError α → Option SendError
  | .error e => some e
  | .ok _ => none
private def failed := sendProtected composition {sender with next := 5} [1] false
private def retry := sendProtected composition failed.1 [1] true
#guard ((sendCause failed.2).bind sendRefusal).map Failure.status == some .resourceExhausted
#guard ((rx (pkt good [1]) 29 false).update.call.last.bind readRefusal).map Failure.status ==
  some .resourceExhausted
#guard sendCause failed.2 == some .allocationFailed && failed.1.next == 6 && !failed.1.busy
#guard (retry.2.toOption.map stamp) == some ⟨6,8⟩
#guard sendCause (sendProtected {composition with routeBound := 52} sender [1] true).2 ==
  some .extent
#guard sendCause (Serialized.emitReply replies good (.value []) false) == some .allocationFailed
#guard (rx (pkt good [1]) 29 false).update.call.last == some .allocationFailed
#guard (rx (pkt (response 1 .invalidArgument 0) [1]) 29 false).update.call.last ==
  some .allocationFailed
private def finalAttempt := sendProtected composition {sender with next := 2^48 - 1} [] false
#guard sendCause finalAttempt.2 == some .allocationFailed
#guard sendCause (sendProtected composition finalAttempt.1 [] true).2 == some .exhausted
private def noHeap := receiveValue composition first.receipt.table
  (arrival 6 [0,0,0,0]) 0xf003 true false
#guard noHeap.readback.bind failure == some .allocationFailed
#guard (noHeap.receipt.table.cells 0x7bf89893).figures.pending == 1
#guard (deliver noHeap.receipt.table (arrival 6 [0,0,0,0])).charge ==
  some (Rpc.debit id04Key (.replay .duplicate))

-- A physical arrival at 4 finishes preflight, pauses, then loses to the arrival at 6.
private def initialRace : Bool := Id.run do
  let a := arrival 4 [0,0,0,0]
  let b := arrival 6 [0,0,0,0]
  let .ok i := Replay.preflight nonuniform a | return false
  let .ok j := Replay.preflight nonuniform b | return false
  let winner := Replay.acquire nonuniform j (stamp b.payload)
  let loser := Replay.transact winner.table i (stamp a.payload)
  let some done := Replay.commit loser.table j | return false
  return i == j && loser.stage == .contended &&
    (done.table.cells i).figures.join == some ⟨6,8⟩
#guard initialRace

-- Same valid CRC, different contracts. An invalid inner value is distinct from a forbidden body.
private def emptySuccess := (Serialized.emitReply emptyRows good (.value []) true).toOption.getD []
#guard (rx ⟨emptySuccess,id06Src,some 0,0xf006,true⟩).update.call.last == some .invalidInput
private def headerOnlyRefusals : Composition Bytes :=
  { replies with
    controlDetail := none
    deployment := ⟨some 0xf0e2,[(0xf006,⟨0xf001,1,1,some ⟨0xf001,1,1⟩,none⟩)]⟩
    policy := ⟨⟨some 0xf0e2,[(0xf006,⟨0xf001,1,1,some ⟨0xf001,1,1⟩,none⟩)]⟩,
      [(0xf006, 20000)], []⟩ }
#guard (receiveReply client tenure headerOnlyRefusals advisory 29 true).charge ==
  some (Rpc.debit id06Key (.wire .corrupt))

-- Reuse the real XCDR2 endpoint with a declared read and write allocation point.
private def xc : Composition XCDR2.Value :=
  ⟨xcdrContract ⟨[],[],8⟩ 0xf004 true true,registry,0xf005,.request,56,56,none,none,
    registryPolicy⟩
#guard xcdrIdentifierValid registry [] 0xf004 2
#guard !xcdrIdentifierValid singleton [⟨0xf00a,3,2⟩] 0xf004 2
#guard xcdrIdentifierValid singleton [⟨0xf00a,3,2⟩,⟨0xf004,3,2⟩] 0xf004 2
#guard !xcdrIdentifierValid singleton [⟨0xf004,3,2⟩,⟨0xf004,3,3⟩] 0xf004 2
#guard [0,1,0xe000,0xffff,0x10000].all fun n =>
  !Rpc.Deployment.valid ⟨none,[(0xf003,{countedDesc with inner := n})]⟩
private def xsend := sendProtected xc sender [] true
#guard Serialized.setup xc && !Serialized.setup {xc with maxExtent := 55}
#guard sendCause (sendProtected xc sender [] false).2 == some .allocationFailed
private def xarrival : Replay.Arrival := ⟨id04Src,xsend.2.toOption.getD [],true,true⟩
#guard (receiveValue xc nonuniform xarrival 0xf005 true true).readback.bind Except.toOption ==
  some []
private def xr := {xc with kind := .response}
private def xp : Rpc.Packet :=
  ⟨(Serialized.emitReply xr good (.value []) true).toOption.getD [],id06Src,some 0,0xf005,true⟩
#guard (receiveReply client tenure xr xp 30 true).result.bind Except.toOption == some (.value [])
#guard (receiveReply client tenure xr xp 30 false).update.call.last == some .allocationFailed

end SerializedCases

section SharedResponseKey
-- Two enabled services at method 257. Vary only the second plan's locality declaration.
private def serverA : RawSource := ⟨"server.example",13107,3,2,257⟩
private def serverB : RawSource := ⟨"server.example",13108,3,2,257⟩
private def planA := plan id06Key serverA
private def planB := plan id06Key serverB
private def zoneB := plan {id06Key with locality := .named "zone.example"} serverB
private def zero : Rpc.Ledger := fun _ _ _ => 0
private def merged : Rpc.Counters := fun _ _ => 0
#guard [planA,planB,zoneB].all fun p => (enable p).isOk
#guard planA != planB && planA.key == planB.key
#guard planA.key.resource == zoneB.key.resource && planA.key != zoneB.key
#guard deriveID id06Key serverA != deriveID id06Key serverB
-- One shared Counters merges both services' refusals into a single total.
#guard Rpc.post (Rpc.post merged (Rpc.debit planA.key .membership))
  (Rpc.debit planB.key .membership) id06Key .membership == 2
#guard Rpc.post merged (Rpc.debit planA.key .membership) zoneB.key .membership == 0
-- Per-plan stores isolate a single post even when the keys agree.
#guard (let once := Rpc.postTo zero planA (Rpc.debit planA.key .membership)
        once planA planA.key .membership == 1 && once planB planB.key .membership == 0 &&
          once zoneB zoneB.key .membership == 0)
#guard (let corrupt := Rpc.debit planA.key (.wire .corrupt)
        let stale := Rpc.debit planA.key .stale
        corrupt.cause != stale.cause &&
          Rpc.post (Rpc.post merged corrupt) stale planA.key .e2e == 2)
private def stores := Rpc.postTo (Rpc.postTo zero planA (Rpc.debit planA.key .membership))
  planB (Rpc.debit planB.key .membership)
#guard stores planA id06Key .membership == 1 && stores planB id06Key .membership == 1
#guard Rpc.postTo zero planA (Rpc.debit id01Key .membership) planA id01Key .membership == 0
end SharedResponseKey

section NativeWaitFailed
open UPProtocol.Wires.Native
--  (`req~wire-native-deadline-acceptance-events~4`): 4th committed outcome (`failed`).
#guard advance (.bounded ⟨10, some 7⟩ none) .sendFailure == .failed
#guard (advance (.bounded ⟨10, some 10⟩ none) .sendFailure).isFailed == true
#guard advance (.bounded ⟨10, some 11⟩ none) .sendFailure == .expired
#guard advance (.bounded ⟨10, some 7⟩ none) .peerLoss == .reportedLoss
#guard (advance (.bounded ⟨10, some 7⟩ none) .peerLoss).isFailed == true
#guard settle .failed (.bounded ⟨10, some 8⟩ none) .accepted == .failed
#guard settle .failed (.bounded ⟨10, some 12⟩ none) .cancel == .failed
#guard settle .reportedLoss (.bounded ⟨10, some 12⟩ none) .accepted == .reportedLoss
-- Silent peer (no peerLoss, only wakes) stays pending at t = D and expires at t > D.
#guard advance (.bounded ⟨10, some 10⟩ none) .wake == .pending
#guard advance (.bounded ⟨10, some 11⟩ none) .wake == .expired

-- Under `req~wire-native-deadline-acceptance-events~4` and
-- `req~wire-e2e-native-profile-v1~2`, nested wait expiry maps to enclosing `.failed`, an already
-- committed enclosing outcome is immutable, and over-aligned zero-size (`N=0, A=64, H=48`)
-- separates Response Value (`E=64`) from header-only Control (`H=48`). The branch check reuses
-- the valid in-scope agreement and the WV12 (64-byte Value) and WV14 (48-byte Control) packets,
-- so the assessor actually selects each response branch rather than only computing sizes.
private def t1bLiveWait : Wait := .bounded ⟨50, some 10⟩ (some ⟨200, some 100⟩)
private def t1bZeroAgr : Agreement := agreement 0 64 []
private def t1bBranch (status : Nat) (bs : Bytes) : Option Shape :=
  (at30 (mode 3) t1bZeroAgr (frame 3 t1bZeroAgr status bs)).outcome.toOption
#guard settleNested .pending t1bLiveWait .expired == .failed &&
  settleNested .cancelled t1bLiveWait .expired == .cancelled
#guard [Progress.pending, .success].all fun inner =>
  settleNested .pending (.bounded ⟨10,some 11⟩ none) inner == .expired &&
  settleNested .pending (.bounded ⟨10,some 10⟩ (some ⟨10,none⟩)) inner == .expired
#guard header (mode 3) == 48 && offset t1bZeroAgr 48 == 64 && extent t1bZeroAgr 48 == 64
#guard wv12.length == 64 && t1bBranch 0 wv12 == some .responseValue
#guard wv14.length == 48 && t1bBranch 10 wv14 == some .finalControl
#guard ((writeOnce (.granted .owned 64) t1bZeroAgr 48 wv14).bind transmit) == some (.sent 1)
#guard ((writeOnce (.granted .owned 64) t1bZeroAgr 48 wv12).bind transmit) == some (.sent 1)

-- All three bodyless rows use only H, even if a Value also occupies exactly H.
#guard [t1bZeroAgr,zeroAgr].all fun a =>
  [response 1 .invalidArgument 0, response 2 .aborted 1, response 3 .aborted 2].all fun r =>
    (Native.emitReply a r none).toOption.any fun bs =>
      bs.length == 48 && writeBranch 48 bs == .headerOnly &&
        ((writeOnce (.granted .owned (extent a 48)) a 48 bs).bind transmit) == some (.sent 1)
#guard (writeOnce (.granted .owned 48) t1bZeroAgr 48 wv14).isNone

-- The copy acquisition makes its
-- single private image from the admitted source, and a later mutation of the shared source
-- changes nothing read through the retained lease; no caller can substitute bytes.
private def t1bLay : Layout := .field "v" 0 2 2 (.scalar .u16 1 2)
private def t1bId : Identity := ⟨"U16", 2, 2, t1bLay, "le64", true⟩
private def t1bCopyAgr : Agreement :=
  ⟨"r", t1bId, t1bId, 0xf0e2, none, 1, ⟨some 0xf0e2, []⟩, .copy 1024 64 true true, none, none⟩
private def t1bCopySrc : Frame :=
  ⟨⟨[7, 0], id01Src, none, 0xf0e2, true⟩, 64, 64, some ⟨t1bId, 1, none⟩, 1, 2, true, .owned⟩
private def t1bCopyMut : Frame :=
  { t1bCopySrc with packet := { t1bCopySrc.packet with bytes := [99, 99] } }
private def t1bAcq := borrow .plain t1bCopyAgr t1bCopySrc .idle
#guard (let r := borrow .plain t1bCopyAgr {t1bCopySrc with writer := none} .idle
        r.loan.isNone && r.image.isNone && r.copies.isEmpty && r.report.charge.isNone &&
          r.report.plainWriter.any fun d => d.route == "r" && d.post (fun _ => 6) "r" == 7)
#guard (let bad := {t1bId with layout := .empty, abi := "be64"}
        let f := {t1bCopySrc with writer := some ⟨bad,1,none⟩}
        let r := borrow .plain t1bCopyAgr f .idle
        r.copies.isEmpty && r.loan.isNone && r.report.charge.isNone &&
          r.report.plainWriter.any fun d => d.post (fun _ => 0) "r" == 1)
#guard [false,true].all fun present =>
  let f := {t1bCopySrc with packet := {t1bCopySrc.packet with present, encoding := 0}}
  let r := borrow .plain t1bCopyAgr f .idle
  r.image.isNone && r.copies.isEmpty && r.loan.isNone && r.report.plainWriter.isNone &&
    reason .plain t1bCopyAgr f == some (if present then .encoding else .missingPayload)
#guard (acquireRecords 31 ⟨0,8⟩ ⟨8,24⟩ true true).isNone
#guard (acquireRecords 32 ⟨0,8⟩ ⟨8,24⟩ true true).any fun records =>
  let f := {t1bCopySrc with exclusive := false, records}
  (borrow .plain t1bCopyAgr f .idle).copies == [2]
#guard (t1bAcq.loan.bind fun (v, l) => readField v l ["v"] 0) == some ⟨.u16, 7⟩ &&
  ((borrow .plain t1bCopyAgr t1bCopyMut .idle).loan.bind fun (vMut, _) =>
    t1bAcq.loan.bind fun (_, l) => readField vMut l ["v"] 0) == some ⟨.u16, 7⟩ &&
  t1bAcq.copies == [2]
-- A short (1-byte) source for the 2-byte identity cannot gain a loan, and makes no copy.
private def t1bCopyShort : Frame :=
  { t1bCopySrc with packet := { t1bCopySrc.packet with bytes := [7] }, initialized := 1 }
#guard (borrow .plain t1bCopyAgr t1bCopyShort .idle).loan.isNone &&
  (borrow .plain t1bCopyAgr t1bCopyShort .idle).copies.isEmpty

-- A serialized reply checks membership before evaluating the time
-- verdict; an undeclared sender stops at `[.membership]` even when the wall clock read fails.
private def t1bRespKey : RouteKey := ⟨.response, 257, none, .named "srv.example"⟩
private def t1bPlan : Plan :=
  ⟨t1bRespKey, [⟨"srv", ⟨"", 13107, 3, 2, 257⟩, t1bRespKey, .name "srv.example"⟩],
    .name "srv.example"⟩
private def t1bClient : Rpc.Client :=
  { tenure := ⟨257, 1, 0⟩, plan := t1bPlan, clientID := 1, sent := ⟨0, 1⟩, deadline := 20 }
private def t1bRawFmt : Serialized.Format := ⟨.raw, 0xf002, 1, false, false⟩
private def t1bDep : Rpc.Deployment := ⟨none, [(0xf010, ⟨0xf002, 2, 1, none, none⟩)]⟩
private def t1bComp : Serialized.Composition Bytes :=
  { inner := Serialized.bytesContract t1bRawFmt, deployment := t1bDep, outer := 0xf010,
    kind := .response, maxExtent := 100, routeBound := 100,
    policy := ⟨t1bDep, [(0xf010, 100)], []⟩ }
private def t1bNonMemberPkt : Rpc.Packet := ⟨[], ⟨"", 9999, 1, 1, 257⟩, none, 0xf010, true⟩
private def t1bNoClkResp := Serialized.receiveReplyClocked t1bClient ⟨257, 1, 0⟩ t1bComp
  t1bNonMemberPkt ⟨none, none, none, false⟩ true
#guard t1bNoClkResp.gates == [.membership] &&
  match t1bNoClkResp.result with | some (.error .membership) => true | _ => false
end NativeWaitFailed

end UPProtocol.Wires.Examples

/-! ## Protobuf wire format

Byte-level examples for the Protobuf registration (`UPProtocol.Wires.Protobuf`, payload
encoding `2`), relocated from `UPProtocol.Examples.Basics` (sections `Encoding` and `Messaging`
and the byte-boundary checks of `Checks`). The wire-agnostic halves of those checks remain in
`UPProtocol.Examples.Basics` under codec-independent registrations. -/

namespace UPProtocol.Wires.Protobuf.Examples
open UPProtocol.Basics

private def localMethod : UUri := ⟨"", 0xC0, 1, 3, 0xF1⟩
private def first : V7 := ⟨1000, 0, 42⟩

section Encoding

#guard uuid ⟨0, 0⟩ = []
#guard uuid ⟨0x102, 0⟩ = [9, 2, 1, 0, 0, 0, 0, 0, 0]
#guard uuid? [17, 3, 0, 0, 0, 0, 0, 0, 0] = some ⟨0, 3⟩
#guard uuid? [9, 1] = none
#guard uuid? [8, 1] = none
#guard uri? .current [10, 0, 16, 1, 24, 1, 32, 1, 40, 251, 195, 2] =
  some ⟨"", 1, 1, 1, 0xa1fb⟩
#guard uri? .current [16, 128, 128, 4] = none
#guard uri? .current [10, 2, 97] = none
#guard uri? .current [10, 1, 255] = none
#guard uri? .current [16, 1, 24, 1, 32, 1] = some ⟨"", 1, 1, 1, 0⟩
#guard uri? .packedAdapter [16, 1, 24, 1, 32, 1] = none
#guard uri? .packedAdapter [10, 0, 16, 1, 24, 1, 32, 1] = some ⟨"", 1, 0, 1, 1⟩
#guard uri? .packedAdapter [24, 1] = none
#guard uri? .packedAdapter [16, 129, 128, 4, 24, 0] = none
#guard uri? .packedAdapter [16, 129, 128, 4, 32, 0] = none
#guard uri? .packedAdapter [10, 0, 16, 129, 128, 4, 24, 0, 32, 0] = some ⟨"", 1, 1, 0, 0⟩
#guard uri? .current [16, 1, 16, 2] = some ⟨"", 2, 0, 0, 0⟩
#guard [(16, 65536), (24, 65536), (32, 256), (40, 65536)].all fun pair =>
  let wide := scalar pair.1 pair.2
  let good := scalar pair.1 1
  (uri? .current (wide ++ good)).isNone && (uri? .current (good ++ wide)).isNone
private def uris : List UUri := [⟨"vcu.my_vin", 257, 420, 1, 32768⟩, UUri.all, localMethod]
#guard batch? .current (batch uris).length (batch uris) = some uris
#guard batch? .current 1 [10, 2, 0] = none
private def detail : UStatus := ⟨ofUCode .unavailable, some "offline", [[10, 1, 97]]⟩
#guard status? (status detail) = some detail
#guard status? [8, 14] = some { code := ofUCode .unavailable }
#guard status? [8] = none
-- The single byte 0x80 has no complete field key, so it is not an Any envelope.
#guard status? [8, 14, 26, 1, 128] = none
#guard !anyValid [128] && anyValid [10, 1, 97] && anyValid []
#guard status? [8, 17] = some { code := 17 } && (UStatus.mk 17 none []).ucode? == none

-- Round trips preserve optional defaults and unknown signed enums before kind validation.
private def nested : DecodedAttributes :=
  { id := some first.pack, kind := -1, source := some localMethod, sink := some localMethod,
    priority := -2, permissionLevel := some 0, commstatus := some (-17), requestId := some ⟨0, 0⟩,
    token := some "", traceparent := some "", encoding := some 0 }
#guard (writeAttributes? nested).bind (uattributes? .current) = some nested
#guard [none, some []].all fun payload =>
  let m : WireMessage := ⟨nested, payload⟩
  (writeMessage? m).any fun bs =>
    umessage? .current bs == some m && sendBytes .current bs none true none == some .invalid
#guard writeMessage? ⟨nested, none⟩ ≠ writeMessage? ⟨nested, some []⟩
#guard (writeStatus? detail).bind status? = some detail
#guard (writeStatus? { detail with details := [[128]] }).isNone

end Encoding



section Messaging
open UPProtocol.Basics.Rpc

private def client : UUri := ⟨"", 1, 1, 1, 0⟩
private def request : UAttributes :=
  { kind := .request, id := some first.pack, source := some client, sink := some localMethod,
    priority := 5, ttl := 10 }
private def call : UMessage := ⟨some request, none⟩
private def responseId := (V7.mk 1005 0 7).pack
private def answer := reply rpcCodec request responseId .empty
private def alter (f : UAttributes → UAttributes) (m : UMessage) : UMessage :=
  { m with attributes := m.attributes.map f }

#guard scalar 48 0 = []
#guard (writeMessage? ⟨{ toDecoded request with kind := -1 }, none⟩).any fun bs =>
  sendBytes .current bs none true none == some .invalid
private def badJson : UMessage :=
  { alter (fun a => { a with encoding := some 3 }) answer with payload := some [255] }
private def offline := Outcome.offline (some (none, []))
private def unavailable := reply rpcCodec request responseId offline
private def unknown := alter (fun a => { a with commstatus := some 99 }) answer
private def missing := alter (fun a => { a with commstatus := none }) answer
private def wrongId := alter (fun a => { a with requestId := some responseId }) answer

#guard canSend badJson && !conforms rpcCodec request .empty badJson
#guard conforms rpcCodec request .empty answer && answer.payload == some []
#guard answer.attributes.bind (·.encoding) = some 2
#guard unavailable.payload = some [8, 14]
#guard conforms rpcCodec request offline unavailable
#guard !conforms rpcCodec request offline { unavailable with payload := some [8, 3] }
#guard !conforms rpcCodec request (.reading 42) { answer with payload := some [8, 41] }
#guard (reply rpcCodec request responseId (.reading 42)).payload = some [8, 42]
#guard conforms rpcCodec request (.offline none) (reply rpcCodec request responseId (.offline none))
#guard consume statusCodec request unavailable true =
  some (.failed 14 (.matched { code := ofUCode .unavailable }))
#guard consume statusCodec request unavailable false = some (.failed 14 .absent)
#guard consume statusCodec request unknown true = some (.failed 99 (.diagnosticOnly { code := 0 }))
#guard consume statusCodec request { unavailable with payload := some [8, 3] } true =
  some (.failed 14 (.diagnosticOnly { code := 3 }))
#guard consume statusCodec request { unavailable with payload := some [8] } true =
  some (.failed 14 .absent)
#guard consume statusCodec request { unknown with payload := some [8, 99] } true =
  some (.failed 99 (.matched { code := 99 }))
#guard (produce? rpcCodec call offline [] 0 1005 7).any fun (out, _) =>
  out == unavailable && out.payload.bind status? == some { code := 14 }
#guard consume statusCodec request missing true = some (.success (some []))
#guard consume statusCodec request wrongId true = none
#guard canSend (alter (fun a => { a with ttl := 0, priority := 0 }) answer)
#guard !canSend (alter (fun a => { a with priority := 8 }) answer)
-- Priority and TTL copies are provider duties, not part of the client key.
#guard consume statusCodec request (alter (fun a => { a with priority := 6 }) answer) true =
  some (.success (some []))
#guard consume statusCodec request (alter (fun a => { a with ttl := 0 }) answer) true =
  some (.success (some []))
#guard !conforms rpcCodec request .empty (alter (fun a => { a with ttl := 0 }) answer)
#guard !canSend (alter (fun a => { a with token := some "" }) answer)
#guard !canSend (alter (fun a => { a with requestId := none }) answer)
#guard !canSend (alter (fun a => { a with requestId := some ⟨0, 0⟩ }) answer)
#guard (produce? rpcCodec call .empty [] 0 1005 7).isSome
#guard (produce? rpcCodec call .empty [] 0 1000 42).isNone
#guard (produce? rpcCodec call .empty [⟨1005, 0, 7⟩] 0 1005 7).isNone


end Messaging

section Checks
open UPProtocol.Basics.Rpc

/-- The sealed client-correlation example: a CS4 request at 1,000 ms with TTL 500. -/
private def q : UAttributes :=
  { kind := .request, id := some (V7.mk 1000 0 1).pack,
    source := some ⟨"app.example", 0x8002, 1, 1, 0⟩,
    sink := some ⟨"hvac.example", 0x8000, 1, 1, 1⟩, priority := 5, ttl := 500 }
/-- Receiver input with omitted status. The receiver defaults it to Ok. -/
private def r : UAttributes :=
  { kind := .response, id := some (V7.mk 1001 0 2).pack,
    source := q.sink, sink := q.source, requestId := q.id, priority := 5, ttl := 500 }
/-- A message without payload. -/
private def msg (a : UAttributes) : UMessage := ⟨some a, none⟩

/-- The provider sends explicit Ok and a present empty Protobuf body. Removing only the
status breaks conformance while leaving the client's observed success unchanged. -/
theorem clientKey_providerOk :
    let ok := reply rpcCodec q (V7.mk 1001 0 2).pack .empty
    let omitted : UMessage := ⟨some { r with encoding := some 2 }, some []⟩
    ok.attributes = some { r with commstatus := some 0, encoding := some 2 } ∧
    ok.payload = some [] ∧ conforms rpcCodec q .empty ok ∧
    conforms rpcCodec q .empty omitted = false ∧
    consume statusCodec q ok true = some (.success (some [])) ∧
    consume statusCodec q omitted true = some (.success (some [])) ∧
    conforms rpcCodec q .empty (msg r) = false := by decide +kernel


/-- Key `2^32` names field `2^29`, one above the protobuf limit. -/
def badKey : UPProtocol.Basics.Bytes := [128, 128, 128, 128, 16, 0]
/-- A ten-byte varint whose tenth byte overflows `2^64`. -/
def bigVar : UPProtocol.Basics.Bytes := [128, 128, 128, 128, 128, 128, 128, 128, 128, 2]

/-- an out-of-range field number and a 64-bit overflow make the envelope malformed, so
status decoding and the provider gate refuse it. -/
theorem protoAny_overflows :
    readVar 5 badKey = some (2^32, [0]) ∧ anyValid badKey = false ∧
    readU64 bigVar = none ∧ anyValid (24 :: bigVar) = false ∧
    (status? (block 26 badKey)).isNone ∧
    (produce? rpcCodec (msg q) (.offline (some (none, [badKey]))) [] 0 1002 1).isNone := by
  decide +kernel

/--  positive controls: an unknown type URL, the largest field number and the largest
unsigned 64-bit value are accepted, and the producer admits a valid envelope. -/
theorem protoAny_controls :
    anyValid [10, 1, 97] ∧ anyValid [248, 255, 255, 255, 15, 0] ∧
    anyValid (24 :: [255, 255, 255, 255, 255, 255, 255, 255, 255, 1]) ∧
    anyValid [0] = false ∧
    (produce? rpcCodec (msg q) (.offline (some (none, [[10, 1, 97]]))) [] 0 1002 1).isSome ∧
    (produce? rpcCodec (msg q) (.offline (some (none, [[128]]))) [] 0 1002 1).isNone := by
  decide +kernel


/-- One eight-byte list with an explicitly present empty authority. -/
def sameBytes : UPProtocol.Basics.Bytes := [10, 0, 16, 1, 24, 1, 32, 1]

/-- the same bytes decode to two distinct UUris; the six-byte form fails the adapter. -/
theorem m10_twoMeanings :
    uri? .current sameBytes = some ⟨"", 1, 1, 1, 0⟩ ∧
    uri? .packedAdapter sameBytes = some ⟨"", 1, 0, 1, 1⟩ ∧
    uri? .current sameBytes ≠ uri? .packedAdapter sameBytes ∧
    uri? .packedAdapter [16, 1, 24, 1, 32, 1] = none := by decide +kernel


/-- The same tag-12 overflow in serialized bytes rejects the enclosing read before validation
(the byte half of `UPProtocol.Basics.Examples.Checks.m11_mergeBoundary`). -/
theorem m11_mergeBoundary_bytes :
    sendBytes .current [10, 4, 96, 128, 128, 4, 10, 2, 96, 1] none true none = none := by
  decide +kernel

-- Real byte fragments exercise enclosing rejection before validation. Both endpoint tags
-- carry the same overflowing major, even though a later fragment supplies a valid major.
#guard [26, 34].all fun tag =>
  let fragment := fun n => block 10 (block tag (scalar 32 n))
  let bad := fragment 256
  let good := fragment 1
  (sendBytes .current (bad ++ good) none true none).isNone &&
    (sendBytes .current (good ++ bad) none true none).isNone
#guard sendBytes .current [10, 1] none true none = none
#guard [none, some []].all fun payload =>
  let a := { q with encoding := payload.map fun _ => 0 }
  (writeMessage? ⟨toDecoded a, payload⟩).any fun bs =>
    sendBytes .current bs none true none == some (.handed ⟨some a, payload⟩)

end Checks

-- uTwin GetLastMessages response octets for the schema fields checked in
-- `UPProtocol.Examples.Execution` (relocated from that module's byte vector).
#guard renderFields
  [.message 2 [.message 1 (uriFields "hub" 7 1 1 32768), .message 2 (statusFields 0 none []),
    .message 3 [.message 1 [.message 1 [.fixed64 1 28672, .fixed64 2 9223372036854775808],
      .scalar 2 1, .message 3 (uriFields "hub" 7 1 1 32768), .scalar 5 2, .scalar 6 0,
      .scalar 12 7], .bytes 2 []]]] =
  [18,72,10,15,10,3,104,117,98,16,7,24,1,32,1,40,128,128,2,
   18,2,8,0,26,49,10,45,10,18,9,0,112,0,0,0,0,0,0,17,0,0,0,0,0,0,0,128,
   16,1,26,15,10,3,104,117,98,16,7,24,1,32,1,40,128,128,2,40,2,48,0,96,7,18,0]

end UPProtocol.Wires.Protobuf.Examples
