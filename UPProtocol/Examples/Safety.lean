import UPProtocol.Spec.Safety
import UPProtocol.Spec.Wires.Window
import UPProtocol.Thm.Safety
import UPProtocol.Examples.Safety.Checksum
import UPProtocol.Examples.Safety.Custody
import UPProtocol.Examples.Safety.Deadlines
import UPProtocol.Examples.Safety.EndToEndFFI
import UPProtocol.Examples.Safety.PendingCleanup
import UPProtocol.Examples.Safety.ProtectedTopic
import UPProtocol.Examples.Safety.Publication
import UPProtocol.Examples.Safety.Replay
import UPProtocol.Examples.Safety.Startup
import UPProtocol.Examples.Safety.StrictMode
import UPProtocol.Examples.Safety.Timing
import UPProtocol.Examples.Safety.Trace
import UPProtocol.Examples.Safety.UUID

/-!
# Executable safety walkthrough

## Main definitions
Named fixtures cover an installed receiver, strict mode locks, silence, replay and cleanup.

## Main theorems
See `UPProtocol.Thm.Safety` for the corresponding general proofs.
-/

namespace UPProtocol.Safety

namespace Examples

/-! ## One dedicated Publish endpoint and a versioned configuration -/

private def timing : Timing :=
  { clock := ⟨1, 65535⟩, binding := .pull true, deadline := 1024, latency := 24,
    resolution := 2, publication := some 10 }

private def budget : Budget :=
  { period := 980, jitter := 20, readDelay := 20, reaction := 30,
    routeLimit := 1134, ftti := 1134 }

private def path (op : Operation) (i : Nat) : Path :=
  { operation := op, worker := i, dispatch := i + 1, wake := i + 2,
    callback := i + 3, atomic := i + 4, waitsFor := none }

private def graph : Graph :=
  { edges := [(54, 75), (75, 76)], named := [76],
    paths := [path .traffic 10, path .arrival 20, path .deadline 30, path .health 40,
      path .send 100, path .drop 110, path .handoff 120, path .expiry 130,
      path .peerFailure 140, path .capacity 150,
      { path (.release .element) 50 with waitsFor := some 76 }, path (.release .binding) 60,
      { path (.release .element) 80 with index := 1 },
      { path (.release .binding) 90 with index := 1 }] }

private def memory : Access :=
  { transport := 1, level := some .b, writer := some .qm, readerRegion := 21,
    peerRegion := 22, immutable := true, protectedCopy := true, serviceWriters := [8] }

private def publisher : Basics.UUri :=
  { authorityName := "publisher.example", typeId := 0x1234, instanceId := 1,
    major := 1, resourceId := 0x8001 }

-- Frozen Data-ID vector ID01. Supply the published tuple independently of the constructor.
private def id01 : List UInt8 :=
  [85, 80, 45, 69, 50, 69, 45, 68, 65, 84, 65, 45, 73, 68, 0, 1, 1, 17, 112,
   117, 98, 108, 105, 115, 104, 101, 114, 46, 101, 120, 97, 109, 112, 108, 101,
   18, 52, 0, 1, 1, 128, 1, 128, 1, 0]

-- Local private agreement. Inner toy schema, wrapper, native and a second wrapper are distinct.
private def formats : Formats := ⟨0xf001, 0xf002, 0xf003, [0xf004], true⟩

private def channel : Channel :=
  { source := publisher, resource := 0x8001, locality := .explicitNone, peer := .explicitNone,
    dataId := 0x75B13AE9, maxInner := 8, formats,
    increasing := true, limit := 2 }

private def pkg : Package :=
  { id := 7, revision := 2, imageRevision := 14, locked := true, provider := 4, epoch := 42,
    writer := 8, context := 6, routeKey := 19, channel, timing, budget, slots := 2, graph, memory,
    costs := { dispatch := 4, fixed := 6, slot := 2, perByte := 1 } }

private def platform : Boundaries :=
  { fresh := fun region n => decide (region = 21 ∧ n ≥ 1),
    transport := fun ctx a => decide (ctx = 6 ∧ a = memory),
    placed := fun region n size => decide (region = 21 ∧ n = 2 ∧ size = 40),
    execution := fun ctx c => decide (ctx = 6 ∧ c = pkg.costs) }

#guard Wires.E2E.tuple (routeKey channel) (rawSource publisher) =
  some (id01.map UInt8.toBitVec)
#guard worst pkg = 182
#guard servicesReady graph
#guard coversSlots graph 2
#guard !(coversSlots graph 3)
#guard qualified pkg
#guard install platform pkg pkg (some .locked) 1 |>.isSome
#guard install platform pkg pkg none 1 |>.isSome
#guard (install platform pkg pkg (some .enforce) 1).isNone
#guard match installChecked platform pkg pkg (some .enforce) 1 with
  | .error (.modeRefused .lockConflict) => true
  | _ => false
#guard (install platform pkg { pkg with slots := 3 } (some .locked) 1).isNone
#guard (install platform pkg { pkg with epoch := 43 } (some .locked) 1).isNone
#guard !(qualified { pkg with costs := ⟨0, 0, 0, 0, 0⟩ })
#guard !(channelReady { channel with maxInner := 2^32 - 31 })
#guard channelReady { channel with maxInner := 2^32 - 33 }
#guard !(access { memory with readerRegion := 22 } 8)
#guard !(access { memory with immutable := false } 8)
#guard !(access { memory with protectedCopy := false, writer := none } 8)
#guard !(servicesReady { graph with paths := [] })
#guard !(servicesReady { graph with named := [] })
#guard !(servicesReady { graph with edges := graph.edges ++ [(76, 60)] })
#guard !(servicesReady { graph with edges := graph.edges ++ [(76, 32)] })

/-! ## Mandatory deadline checks and four-state mode lock -/

private def modes : List Mode := [.off, .report, .enforce, .locked]

private def badTiming : Timing :=
  { timing with latency := 1025, publication := some 1 }

private def badBudget : Budget :=
  { period := 1024, jitter := 0, readDelay := 0, reaction := 0, routeLimit := 3077,
    ftti := 3077 }

private def badPackage : Package :=
  { pkg with timing := badTiming, budget := badBudget }

#guard reactionFits badTiming badBudget
#guard modes.all fun m =>
  let actual := { badPackage with locked := decide (m = .locked) }
  (install platform actual actual (some m) 1).isNone &&
    match installChecked platform actual actual (some m) 1 with
    | .error (.deadlineRefused .belowLatency) => true
    | _ => false
#guard deadlineError { timing with deadline := 1000 } = some .tooShort
#guard deadlineError { timing with resolution := 0 } = some .resolution
#guard deadlineError { timing with binding := .push } = some .pushLatency
#guard deadlineError { timing with binding := .pull false } = some .noReports
#guard deadlineError { timing with clock := ⟨2, 65535⟩, deadline := 1000 } = none
#guard (selectMode true (some .enforce)).isNone
#guard (selectMode true none).isSome
#guard (install platform pkg pkg (some .locked) 0).isNone

/-! ## Silence, real arrivals, suspension and the watchdog -/

private def first : Monitor := enterMonitor 0
private def check (m : Monitor) (atTick : Nat) (early : Bool) : Monitor :=
  monitorStep timing 2 m atTick (.check m.serial early)

private def credited : Monitor := check first 1049 true
private def nextGap : Monitor := monitorStep timing 2 credited 1060 (.arrival 1040 false)
private def noJ : Timing := { timing with publication := none }

#guard timing.detection = some 1084
#guard reactionFits timing budget
#guard !(reactionFits timing { budget with routeLimit := 1133 })
#guard noJ.detection = none
#guard (monitorStep noJ 2 first 1051 (.check 0 false)).count.value = 1
#guard (check first 1048 true).count.value = 0
#guard (check first 1050 false).count.value = 0
#guard (check first 1051 false).count.value = 1
#guard (check credited 1052 true).count.value = 1
#guard nextGap.serial = 1
#guard (monitorStep timing 2 nextGap 2300 (.check 0 false)).count.value = 1
#guard (check nextGap 2300 false).count = ⟨2, true⟩
#guard (monitorStep timing 2 first 500 .hint).origin = 0
#guard (monitorStep timing 2 first 1051 (.arrival 1050 false)).visible.value = 1
#guard (serve timing 2 first ⟨1051, 1060, 1080, 1110⟩).reacted = some 1110
#guard (serve timing 2 first ⟨500, 510, 530, 560⟩).reacted = none
#guard recordedGap ⟨0, 24⟩ ⟨1, 1⟩ = none
#guard lateReport timing ⟨10, 35⟩
#guard watchdogReady 1 ⟨2^28 - 1, 2^22 - 1⟩
#guard !(watchdogReady 1 ⟨2^28, 0⟩)
#guard !(watchdogReady 1 ⟨0, 2^22⟩)
#guard reuses [(1, .call 0), (3, .call 0), (4, .peer 0)] (.call 0) 1 4 = 1
#guard (supervise 10 10 ⟨1, 0, false⟩ (.access 1)).2
#guard !(supervise 10 11 ⟨1, 0, false⟩ (.access 1)).2
#guard !(supervise 10 12 ⟨1, 11, true⟩ (.access 1)).2
#guard (supervise 10 12 ⟨1, 11, true⟩ .restart).1.epoch = 2

/-! ## Protected serialized samples -/

private def msgId (n : Fin (2^48)) : Basics.UUID := Basics.V7.pack ⟨n, 0, 7⟩

private def attrs : Basics.UAttributes :=
  { kind := .publish, id := some (msgId 10), source := some publisher,
    encoding := some formats.outer, ttl := 5 }

private def message (block : Block) : Envelope :=
  let raw := serialize block
  { attributes := attrs, metadataBytes := raw.size, payload := some raw }

private def frame (n : Nat) (bytes : List UInt8) : Block :=
  sealBlock (header channel ⟨42, n⟩ bytes.length) bytes

private def good : Envelope := message (frame 0 [1, 7])

private def corrupt : Envelope :=
  message { frame 0 [1, 7] with payload := [1, 8] }

private def takeNow (e : Envelope) (h : History := {}) : Receipt :=
  receive channel h e (some 15) false

private def wrongSource : Envelope :=
  { good with attributes := { attrs with source := some { publisher with authorityName := "" } } }

#guard crc [49, 50, 51, 52, 53, 54, 55, 56, 57] = 0x995dc9bbdf1939fa
#guard crc [0, 0, 0, 0] = 0xf4a586351e1b9f4b
#guard crc [242, 1, 131] = 0x319c27668164f1c6
#guard crc [15, 170, 0, 85] = 0x54c5d0f7667c1575
#guard crc [0, 255, 85, 17] = 0xa63822be7e0704e6
#guard crc [51, 34, 85, 170, 187, 204, 221, 238, 255] = 0x701eceb219a8e5d5
#guard crc [146, 107, 85] = 0x5faa96a9b59f3e4e
#guard crc [255, 255, 255, 255] = 0xffffffff00000000

private def cs01 : Block :=
  sealBlock [117, 177, 58, 233, 0, 0, 0, 39, 0, 1, 2, 3, 4, 5,
    1, 2, 3, 4, 5, 6, 7, 8, 9, 10] [8, 1, 18, 3, 97, 98, 99]

#guard cs01.tag = 0x2d9201a6615b93c0
#guard parseBlock (serialize cs01) = some cs01
private def sender (n : Nat) : Sender := ⟨channel, 42, n⟩

#guard openPublisher channel 42 = some (sender 0)
#guard openPublisher channel (2^80) = none
#guard (encode (sender 0) [1, 7] false false).block = some (frame 0 [1, 7])
#guard (encode (sender 0) [1, 7] true false).sender = sender 0
#guard (encode (sender 5) [1, 7] false true).sender = sender 6
#guard (encode (sender (2^48 - 1)) [] false false).sender = sender (2^48)
#guard (encode (sender (2^48)) [] false false).error = some .exhausted
#guard sendTrace (sender 0) [⟨[], false, false⟩, ⟨[], true, false⟩, ⟨[], false, true⟩] =
  sender 2
#guard (takeNow good).value = some 7
-- S09 one traced take: TTL, protection and E2E decode each execute once, in order, and the
-- traced receipt is the plain take's receipt.
private def goodTrace := takeSampleTrace channel {} good (some 15) false
#guard goodTrace.2 = [.ttl, .protection, .e2eDecode]
#guard goodTrace.1.value = (takeNow good).value
#guard (takeNow (message (frame 0 []))).value = some 0
#guard (takeNow { good with payload := some #[], metadataBytes := 0 }).error = some .corrupt
#guard (receive channel {} wrongSource none false).error = some .undeclaredSource
#guard (receive channel {} { good with attributes := { attrs with kind := .request } }
  none false).error = some .metadata
#guard (receive channel {} good (some 16) false).error = some .expired
#guard (receive channel {} good none false).error = some .clock
#guard (receive channel {} { good with attributes := { attrs with ttl := 0 } }
  none false).value = some 7
#guard (takeNow { good with attributes := { attrs with encoding := some 3 } }).error =
  some .unprotected
#guard (takeNow corrupt).error = some .corrupt
#guard (takeNow (message (frame 0 [1, 8]))).value = some 8
#guard (takeNow { good with attributes := { attrs with
  source := some { publisher with major := 2 } } }).error = some .mismatch
#guard (receive channel {} good (some 15) true).history.refused .busy = .exact 1
#guard (takeNow good (takeNow good).history).error = some .duplicate

private def malformed : Receipt := takeNow (message (frame 0 [7]))

#guard malformed.error = some .inner
#guard (takeNow good malformed.history).error = some .duplicate
#guard (takeNow (message (frame 1 [1, 9])) malformed.history).value = some 9

/-! ## Canonical delivery, optional Publish routing and assignment boundaries -/

private def withHost (host : String) : Basics.UUri := { publisher with authorityName := host }

private def identityCase (configured observed : String) (id : UInt32) : Bool :=
  let c := { channel with source := withHost configured, dataId := id }
  let packet := message (sealBlock (header c ⟨42, 0⟩ 2) [1, 7])
  let e := { packet with attributes := { attrs with source := some (withHost observed) } }
  channelReady c && expectedId c e == some id &&
    (receive c {} e (some 15) false).value == some 7

-- ID14/15 and ID16/17. The raw spellings remain distinct.
#guard identityCase "[0:0:0:0:0:ffff:c000:201]" "[::ffff:192.0.2.1]" 0x09b5f5ed
#guard identityCase "[0000:0000:0000:0000:0000:ffff:c000:0201]" "[::ffff:192.0.2.1]" 0x09b5f5ed
#guard identityCase "[va.foo:bar]" "[vA.Foo:BAR]" 0xa4ce535b
#guard !(identityCase "publisher.example" "publisher.example" 0)
#guard (takeNow { good with attributes := { attrs with
  sink := some { Basics.UUri.all with authorityName := "site.example" } } }).value = some 7
#guard (takeNow { good with attributes := { attrs with sink := some publisher } }).error =
  some .metadata
#guard ["*", "[::1::]", "bad/host", "bad port", "x:1"].all fun host =>
  let e := { good with attributes := { attrs with source := some (withHost host) } }
  decide (preflight channel e = some .metadata)
#guard !(metadataOK { good with attributes := { attrs with id := none } })
#guard !(metadataOK { good with attributes := { attrs with id := some ⟨0, 0⟩ } })
#guard !(metadataOK { good with payload := none, metadataBytes := 0 })
#guard !(metadataOK { good with attributes := { attrs with encoding := none } })

private def localPublisher : Channel :=
  { channel with
    source := withHost "", locality := .named "publisher.example",
    peer := .named "publisher.example",
    receiverConfigured := .name "publisher.example",
    peerConfigured := .name "publisher.example" }

#guard channelReady localPublisher
#guard (receive localPublisher {} wrongSource (some 15) false).value = some 7
#guard !(channelReady { localPublisher with peer := .missing })
#guard !(channelReady { localPublisher with locality := .missing })
#guard !(channelReady { localPublisher with locality := .named "" })
#guard !(channelReady { localPublisher with locality := .explicitNone })
#guard !(channelReady { localPublisher with locality := .named "other" })
#guard Wires.E2E.context .explicitNone = some ""
#guard Wires.E2E.context .missing = none

private def formatReady (f : Formats) : Bool :=
  channelReady { channel with formats := f }

#guard carriedId 65536 = none
#guard carriedId (2^32) = none
#guard carriedId 0xffff = some 0xffff
#guard !formatReady { formats with agreed := false }
#guard [0, 1, 0xe123, 0xffff, 0xf002, 0xf003, 0xf004].all fun id =>
  !formatReady { formats with outer := id }
#guard formatReady { formats with outer := 0xfffe }
#guard metadataOK { good with attributes := { attrs with encoding := some 0xffff } }
#guard !(channelReady { channel with limit := 0 })
#guard !(channelReady { channel with limit := 256 })
#guard channelReady { channel with limit := 255 }

/-! ## Replay diagnostics and resynchronization -/

private def atFour : History := (takeNow (message (frame 4 []))).history
private def skipped : History := (takeNow (message (frame 6 [])) atFour).history
private def late : Receipt := takeNow (message (frame 5 [])) skipped

#guard pending skipped = 1
#guard skipped.joinedAt = some ⟨42, 4⟩
#guard skipped.neverArrived = {}
#guard skipped.adoption = none
private def contended := (receive channel {} good (some 15) true).history
#guard (takeNow good contended).history.neverArrived = {}
#guard (takeNow (message (frame 4 [])) contended).history.neverArrived = {}
#guard skipped.gaps = .exact 1
#guard skipped.lost = .exact 0
#guard skipped.ref.map (·.window.holes) = some [5]
#guard late.error = some .late
#guard late.history.late = .exact 1
#guard (takeNow (message (frame 5 [])) late.history).error = some .duplicate
#guard (takeNow (message (frame 69 [])) skipped).history.lost = .exact 1
#guard (takeNow (message (frame 69 [])) late.history).history.lost = .exact 0
#guard (judgeWindow ⟨5, 100, []⟩ 4).refusal = some .belowFloor
#guard (judgeWindow ⟨5, 100, []⟩ 5).refusal = some .outside
#guard saturating (2^32 - 1) 1 = 2^32 - 1
#guard recovery [0, 1, 2] = [some .stale, some .stale, none]
#guard recovery [1, 0, 2] = [some .stale, some .stale, some .stale]
#guard recovery [0, 2, 1, 3] = [some .stale, some .stale, some .stale, none]
#guard (replay true 2 skipped.ref ⟨43, 0⟩).change = .restart
#guard (replay true 2 skipped.ref ⟨43, 0⟩).lost = 1

private def recordStamp (h : History) (s : Stamp) : History :=
  remember h s (replay true 2 h.ref s)

/-- A resynchronization run of another, older incarnation, one stamp per counter. -/
private def runOf (h : History) (incarnation : Nat) (cs : List Nat) : History :=
  cs.foldl (fun h c => recordStamp h ⟨incarnation, c⟩) h

-- This immediate restart adds no contribution. There is no earlier publication to retain.
private def restart := recordStamp atFour ⟨43, 1⟩
#guard restart.adoption = none
#guard restart.neverArrived = {} && restart.undelivered = .exact 0
#guard restart.restarts = .exact 1 && restart.resyncs = .exact 0
-- A genuine run adoption at counter 2^32 + 1 after two arrivals: the never-arrived count lands on
-- M = 2^32 - 1, which is saturated (never exact), beside a saturated not-delivered figure.
private def joinedHigh := recordStamp {} ⟨50, 0⟩
private def saturated := runOf joinedHigh 42 [2^32 - 1, 2^32, 2^32 + 1]
#guard saturated.adoption = some ⟨⟨42, 2^32 + 1⟩, .saturated, .saturated⟩
#guard saturated.neverArrived = { value := 2^32 - 1, saturated := true } &&
  saturated.undelivered = .saturated
#guard (runOf joinedHigh 42 [2^32 + 5, 2^32 + 6, 2^32 + 7]).neverArrived =
  { value := 2^32 - 1, saturated := true }
#guard saturated.evidence.uncertain.isEmpty && !saturated.evidence.overflow
-- The lost 42:0 arrival cannot affect the 40 prefix. A lost 40:0 does.
#guard (runOf (recordStamp contended ⟨42, 4⟩) 40 [1, 2, 3]).neverArrived = { value := 1 }
#guard (runOf (contend atFour ⟨40, 0⟩) 40 [1, 2, 3]).neverArrived = { incomplete := true }
#guard missingPrefix (recordStamp contended ⟨42, 4⟩) ⟨43, 0⟩ = .exact 0
#guard (runOf { atFour with evidence.seen := [⟨0, 41⟩] } 41 [2, 3, 4]).adoption =
  some ⟨⟨41, 4⟩, .exact 4, .exact 1⟩

-- SS11 uses every intermediate delivery. Five was consumed and has no late copy.
private def failedFive := encode (sender 5) [1, 5] false true
private def emittedSix := encode failedFive.sender [1, 6] false false

#guard failedFive.error = some .encode
#guard emittedSix.block = some (frame 6 [1, 6])
#guard (encode emittedSix.sender [] false false).block = some (frame 7 [])
#guard (encode (encode (sender (2^48 - 1)) [] false true).sender [] false false).error =
  some .exhausted

private def through68 :=
  (List.range' 7 62).foldl (fun h n => recordStamp h ⟨42, n⟩) skipped

#guard pending through68 = 1
#guard through68.lost = .exact 0
#guard (recordStamp through68 ⟨42, 69⟩).lost = .exact 1
#guard pending (recordStamp through68 ⟨42, 69⟩) = 0

-- FG7 injects arithmetic states only into accumulating counters, never the pending gauge.
private def injected (f : Figure) : History :=
  { lost := f, gaps := f, late := f, restarts := f, resyncs := f, refused := fun _ => f }

private def figuresAdvance (before after : Figure) : Bool :=
  let h := injected before
  let advance := fun d => remember h ⟨1, 0⟩ d
  let losses := advance { next := none, gap := true, lost := 1 }
  let lateCopy := advance { next := none, refusal := some .late }
  let restarted := advance { next := none, change := .restart }
  let adopted := advance { next := none, change := .resync }
  let kinds : List Fault := [.busy, .belowFloor, .outside, .duplicate, .late, .stale]
  decide (losses.gaps = after ∧ losses.lost = after ∧ lateCopy.late = after ∧
    restarted.restarts = after ∧ adopted.resyncs = after) &&
    kinds.all fun k => decide ((refuse h k).refused k = after)

#guard figuresAdvance (.exact (2^32 - 3)) (.exact (2^32 - 2))
#guard figuresAdvance (.exact (2^32 - 2)) .saturated
#guard figuresAdvance .saturated .saturated
-- S07 boundary: `M - 1` is exact and landing on `M = 2^32 - 1` saturates.
#guard figure (2^32 - 2) = .exact (2^32 - 2) && figure (2^32 - 1) = .saturated
-- S07/W08 mixed sequence from seed `2^32 - 3`: +5 saturates, unknown keeps the capped count and
-- saturation while marking incomplete, and +2 changes nothing; an unsaturated control keeps its
-- known mass beside the incomplete flag.
private def seeded : CumulativeFigure := { value := 2^32 - 3 }
#guard seeded.add (.exact 5) = { value := 2^32 - 1, saturated := true }
#guard ((seeded.add (.exact 5)).add .unknown).add (.exact 2) =
  { value := 2^32 - 1, saturated := true, incomplete := true }
#guard ((({} : CumulativeFigure).add (.exact 3)).add .unknown).add (.exact 2) =
  { value := 5, incomplete := true }
#guard !(((seeded.add (.exact 5)).add .unknown).isExact)
#guard (recordStamp through68 ⟨42, 69⟩).evidence.uncertain == [⟨4, 42⟩]
#guard (runOf (recordStamp through68 ⟨42, 69⟩) 41 [1, 2, 3]).neverArrived =
  { value := 1 }

-- FG7 request control. The corresponding Publish late frame fills without delivery.
private def requestFull := Wires.Replay.judge .request (Wires.Replay.start 4) 68
private def requestFill := Wires.Replay.judge .request requestFull.window 30

#guard requestFull.gap
#guard requestFull.window.seenBitmap.toList.count false = 63
#guard requestFill.window.seenBitmap.toList.count false = 62
#guard requestFill.refusal = none
#guard pending (recordStamp atFour ⟨42, 68⟩) = 63
#guard pending (recordStamp (recordStamp atFour ⟨42, 68⟩) ⟨42, 30⟩) = 62

/-! ## Installed mixed traffic and autonomous cleanup -/

private def offer (who : Nat) (e : Envelope) (n := 0) (serial := 1) : Input :=
  .offer who e (some 15) ⟨10, serial, n⟩

private def traffic : List Input :=
  [offer 4 good, offer 8 corrupt, .take 0 (some 15) false,
   offer 8 good 1, offer 8 corrupt 2, .take 0 (some 15) false,
   .report ⟨⟨10, 12⟩, 1, 0⟩, .report ⟨⟨10, 12⟩, 1, 2⟩, .report ⟨⟨10, 12⟩, 1, 1⟩]

private def initial : Receiver pkg := { instanceId := 1 }

private def active : Receiver pkg := runTimely pkg initial traffic
private def held : Cell := active.cells 0
private def ticket : Token := token (poolId pkg 1) 0 held
private def returning : Receiver pkg := runTimely pkg active [.submit ticket, .service 0]
private def done : Receiver pkg := runTimely pkg returning [.complete ticket .returned]

#guard (install platform pkg pkg (some .locked) 1).any fun r =>
  decide (((runTimely pkg r traffic).cells 0).bytes = [7])
#guard active.losses (.other .excluded) = 1
#guard active.losses .e2e = 1
#guard active.losses .newest = 1
#guard held.stage = .held
#guard (stepTimely pkg active (.take 0 none false)).refusal = some .pressure
#guard (stepTimely pkg active (.offer 8 wrongSource (some 15) ⟨12, 1, 3⟩)).cost = 44
#guard (stepTimely pkg active
  (.offer 8 (message (frame 1 (List.replicate 9 0))) (some 15) ⟨12, 1, 3⟩)).cost = 10
#guard (stepTimely pkg active (.submit ticket)).cost = 12
#guard ((stepTimely pkg active (.forget ticket)).next.cells 0).stage = .forgotten
-- Only a labelled wait on the policy-named dependency 76 of the element's slot 0 is
-- admissible (waiting, charge kept). An unlabelled wait, a wait on another dependency, or any
-- wait after the policy's names are removed is an explicit contract failure, charge kept.
#guard approvedWaits graph = [(.element, 0, 76)]
#guard (stepTimely pkg returning (.complete ticket (.waits ⟨.element, 0, 76, false⟩))).status =
  some .waiting
#guard (stepTimely pkg returning (.complete ticket .blocked)).status = some .failed
#guard ((stepTimely pkg returning (.complete ticket .blocked)).next.cells 0).contractFailures = 1
#guard ((stepTimely pkg returning (.complete ticket .blocked)).next.cells 0).stage = .executing
#guard (stepTimely pkg returning (.complete ticket (.waits ⟨.element, 0, 75, false⟩))).status =
  some .failed
#guard (approvedWaits { graph with named := [] }) = []
#guard (stepTimely pkg returning (.complete ticket .incomplete)).status = some .waiting
#guard (stepTimely pkg returning (.complete ticket .panic)).status = some .failed
#guard (stepTimely pkg returning (.complete ticket .reentry)).status = some .rejected
#guard (done.cells 0).stage = .free
#guard (done.cells 0).elementCredits = 1
#guard (done.cells 0).bindingCredits = 1
#guard (stepTimely pkg done (.complete ticket .returned)).status = some .rejected
#guard !(supportedRelease none none (some 1))
#guard !(supportedRelease (some 1) none none)

private def twin : Pool := fun _ => returning.cells 0

#guard (updatePool (poolId pkg 1) 2 twin 1 (.confirm ticket .returned)).2 = .rejected
#guard (updatePool (poolId pkg 1) 2 twin 0 (.confirm ticket .returned)).2 = .restored
#guard (stepTimely pkg returning (.complete { ticket with generation := 0 } .returned)).status =
  some .rejected

-- Independently exercise binding-owned credit and a blocked dispatch in the same pool.
private def bindingTrace : List (Nat × Command) :=
  let t : Token := { pool := poolId pkg 1, index := 1, owner := .binding, generation := 1 }
  [(1, .acquire .binding [9]), (1, .submit t), (1, .dispatch),
   (1, .confirm t .blocked), (1, .confirm t .returned), (1, .confirm t .returned)]

private def released : Cell := runPool (poolId pkg 1) 2 (fun _ => {}) bindingTrace 1

#guard released.stage = .free
#guard released.physical = 1
#guard released.bindingCredits = 1
#guard released.elementCredits = 1
#guard released.issued = 1

/-! ## Push admission, pull acquisition, loss accounting and restart -/

private def pushTiming := { timing with binding := .push, latency := 0 }

private def pushPkg : Package := { pkg with timing := pushTiming }

private def newer : Envelope :=
  { message (frame 1 [1, 8]) with attributes := { attrs with id := some (msgId 16) } }

private def missing : Envelope :=
  { attributes := { attrs with encoding := none }, metadataBytes := 0, payload := none }

private def otherFormat := { good with attributes := { attrs with encoding := some 0xf002 } }

private def push (e : Envelope) (wall : Option Nat) (n := 0) : Input :=
  .offer 8 e wall ⟨16, 1, n⟩
private def base : Receiver pushPkg := { instanceId := 1 }
private def stale := stepTimely pushPkg base (push good (some 16))
private def queued := runTimely pushPkg base [push good (some 15)]

#guard stale.refusal = some .expired
#guard stale.next.binding.sample = none
#guard stale.next.monitor.serial = 0
#guard (stepTimely pushPkg queued (push good (some 16) 1)).next.binding.sample = some good
#guard (stepTimely pushPkg queued (.take 0 (some 16) false)).refusal = some .expired
#guard (install platform pushPkg pushPkg (some .locked) 1).any fun r =>
  let state := runTimely pushPkg r [push good (some 16), push newer (some 16)]
  let out := stepTimely pushPkg state (.take 0 (some 16) false)
  out.delivered == some 8 && out.next.losses (.other .expired) == 1 &&
    out.next.losses .newest == 0 && out.next.monitor.serial == 1
#guard (stepTimely pushPkg base (push wrongSource none)).refusal = some .undeclaredSource
#guard (stepTimely pushPkg base (push missing none)).refusal = some .clock
#guard (stepTimely pushPkg base (push otherFormat (some 16))).refusal = some .expired
#guard (stepTimely pushPkg queued (push missing none 1)).next.monitor = queued.monitor
#guard [missing, otherFormat].all fun e =>
  let out := stepTimely pushPkg base (push e (some 15))
  decide (out.refusal = some .unprotected ∧ out.loss = some .unprotected) &&
    out.next.losses .unprotected == 1 && out.next.losses .e2e == 0
#guard (runTimely pushPkg base [push { good with payload := some #[], metadataBytes := 0 } (some 15),
  .take 0 (some 15) false]).losses .e2e = 1
#guard (stepTimely pushPkg queued (push newer (some 16) 1)).loss = some .newest
#guard (stepTimely pushPkg queued (push newer (some 16) 1)).next.monitor.serial = 2
#guard (stepTimely pushPkg queued (push newer (some 16) 1)).next.binding.sample = some good

private def evictPkg : Package := { pushPkg with dropOldest := true }

private def evicted := runTimely evictPkg { instanceId := 1 }
  [push good (some 15), push newer (some 16) 1]

#guard evicted.losses .oldest = 1
#guard evicted.losses .newest = 0
#guard evicted.binding.sample = some newer
#guard evicted.binding.acquired = 2
#guard evicted.binding.released = 1
#guard (stepTimely pkg active (.take 0 none false)).loss = none
#guard (stepTimely pkg active (.take 0 none false)).next.blockedPolls = 1

private def pullStale :=
  let q := stepTimely pkg initial (.offer 8 good (some 16) ⟨10, 1, 0⟩)
  stepTimely pkg q.next (.report ⟨⟨10, 20⟩, 1, 0⟩)
#guard pullStale.next.monitor.origin = 20
#guard pullStale.next.binding.sample = some good
#guard (stepTimely pkg pullStale.next (.take 0 (some 16) false)).refusal = some .expired
#guard
  let q := stepTimely pkg initial (.offer 8 good none ⟨0, 1, 0⟩)
  let out := stepTimely pkg q.next (.report ⟨⟨0, 25⟩, 1, 0⟩)
  q.next.monitor.serial == 0 && out.refusal.isNone && out.reporting == some ⟨true, false⟩ &&
    out.next.monitor.serial == 1 && out.next.monitor.origin == 25
-- A pull arrival recorded at 12 ends its band at 1062. A read at 1063 may be stale,
-- but a completed transport receive at 1063 is an ordered service point: it checks the gap and
-- publishes, independently of queue success and without recording an arrival, so the next read
-- at 1064 sees the miss. An unstamped take alone is only a sub-operation.
private def gap12 := runTimely pkg initial
  [.offer 8 good (some 16) ⟨10, 1, 0⟩, .report ⟨⟨10, 12⟩, 1, 0⟩]
#guard gap12.monitor.origin = 12
#guard ((runTimely pkg gap12 [.observe (.read 1063), .received 0 1063 (some 16) false,
  .observe (.read 1064)]).monitor.readout.map (·.value)) = some 1
#guard ((runTimely pkg gap12 [.observe (.read 1063), .received 0 1063 (some 16) false,
  .observe (.read 1064)]).monitor.serial) = gap12.monitor.serial
#guard ((runTimely pkg gap12 [.observe (.read 1063), .take 0 (some 16) false,
  .observe (.read 1064)]).monitor.readout.map (·.value)) = some 0
#guard
  let q := stepTimely pkg initial (.offer 8 good none ⟨20, 1, 0⟩)
  let bad := stepTimely pkg q.next (.report ⟨⟨20, 10⟩, 1, 0⟩)
  bad.refusal == some .arrivalReport && bad.next.monitor.serial == 0 &&
    bad.next.pendingReport 0 == some 20 && bad.next.binding == q.next.binding
#guard active.monitor.serial = 3
#guard active.binding.acquired = 3
#guard active.binding.released = 3
#guard [0, 1, 2].all fun n => (active.pendingReport n).isNone

-- Emit the overflow first. The earlier actual tick remains valid once, despite reordering.
#guard
  let q := stepTimely pkg initial (offer 8 good)
  let drop := stepTimely pkg q.next (.offer 8 newer (some 16) ⟨11, 1, 1⟩)
  let newest := stepTimely pkg drop.next (.report ⟨⟨11, 12⟩, 1, 1⟩)
  let old := stepTimely pkg newest.next (.report ⟨⟨10, 13⟩, 1, 0⟩)
  let repeatOld := stepTimely pkg old.next (.report ⟨⟨10, 14⟩, 1, 0⟩)
  drop.loss == some .newest && drop.next.monitor.serial == 0 &&
    newest.reporting == some ⟨false, false⟩ && newest.next.monitor.serial == 1 &&
    newest.next.monitor.origin == 12 && old.reporting == some ⟨false, true⟩ &&
    old.next.monitor.serial == 2 && old.next.monitor.origin == 13 &&
    old.next.binding.sample == some good && old.next.binding == drop.next.binding &&
    repeatOld.refusal == some .staleReport && repeatOld.next.monitor == old.next.monitor
#guard (runTimely pkg active (scheduledInputs [⟨1061, 3, true⟩] 3
  ⟨1063, 1072, 1092, 1122⟩)).monitor.reacted = some 1122
#guard (reinstall platform pkg pkg (some .locked) active).isNone
#guard (reinstall platform pkg pkg (some .locked) pullStale.next).isNone
#guard (reinstall platform pkg pkg (some .locked) done).any fun fresh =>
  let second := runTimely pkg fresh [offer 8 newer 0 fresh.instanceId,
    .report ⟨⟨10, 12⟩, fresh.instanceId, 0⟩, .take 0 (some 16) false]
  let old := stepTimely pkg second (.submit ticket)
  fresh.instanceId == 2 && decide (old.status = some .rejected) &&
    decide ((old.next.cells 0).stage = .held ∧ (old.next.cells 0).bytes = [8])

/-! ## Vertical composition boundary checks -/

-- Push skips preflight but charges the Data-ID authority. Pull performs full admission.
private def pushTakePlan := takePlan pushPkg queued 0 (some 15) false
private def pullQueued := (stepTimely pkg initial (offer 8 good)).next
private def pullTakePlan := takePlan pkg pullQueued 0 (some 15) false

#guard queued.binding.queued = some (.validatedPush good)
#guard AdmissionStage.preflight ∉ pushTakePlan.admissionStages
#guard pushTakePlan.metaExamined = 17 && good.idBytes = 17
#guard (stepTimely pushPkg queued (.take 0 (some 15) false)).cost = 65
#guard (stepTimely pushPkg queued (.take 0 (some 16) false)).cost = 48
#guard pushTakePlan.value = some 7
#guard (stepTimely pushPkg queued (.take 0 (some 15) false)).delivered = some 7
#guard pullQueued.binding.queued = some (.rawPull good)
#guard AdmissionStage.preflight ∈ pullTakePlan.admissionStages
#guard pullTakePlan.metaExamined = good.metadataWorkBytes
#guard pullTakePlan.value = some 7

-- typed checkChannel / installChecked / reinstallChecked preserve lower diagnostics.
private def noLocalityChannel : Channel := { channel with locality := .missing }
private def emptyAuthPublisher : Basics.UUri := { publisher with authorityName := "" }
private def anotherSender := publisherRelation { channel with source := withHost "other.example" }
#guard
  let c := { noLocalityChannel with additionalSenders := [anotherSender] }
  let p := { pkg with channel := c }
  match installChecked platform p p (some .locked) 1 with
  | .error (.channelRefused (.receivingPlanRefused iss)) =>
    iss.problem == .missingLocality && iss.origin == .receiver && iss.sendingRole.isNone &&
      iss.receivingRole == "protected-topic-receiver" &&
      iss.affectedSenders == [rawSource publisher, anotherSender.sender]
  | _ => false
private def badPeerChannel : Channel :=
  { channel with
    source := emptyAuthPublisher, locality := .named "a.example", peer := .explicitNone,
    receiverConfigured := .name "a.example", peerConfigured := .unconfigured }
private def badAccessMemory : Access := { memory with readerRegion := 22 }
private def badAccessPlatform : Boundaries :=
  { fresh := fun region n => decide (region = 22 ∧ n ≥ 1),
    transport := fun ctx a => decide (ctx = 6 ∧ a = badAccessMemory),
    placed := fun region n size => decide (region = 22 ∧ n = 2 ∧ size = 40),
    execution := fun ctx c => decide (ctx = 6 ∧ c = pkg.costs) }

#guard (installChecked platform pkg pkg (some .locked) 1).isOk
#guard (installChecked platform pkg pkg (some .locked) 1).toOption.isSome ==
  (install platform pkg pkg (some .locked) 1).isSome
#guard match checkChannel noLocalityChannel with
  | .error (.receivingPlanRefused iss) =>
      iss.receivingRole == "protected-topic-receiver" && iss.sendingRole.isNone &&
        iss.problem == .missingLocality && iss.affectedSenders == [rawSource publisher]
  | _ => false
#guard match installChecked platform { pkg with channel := noLocalityChannel }
    { pkg with channel := noLocalityChannel } (some .locked) 1 with
  | .error (.channelRefused (.receivingPlanRefused iss)) =>
      iss.receivingRole == "protected-topic-receiver" && iss.problem == .missingLocality &&
        iss.origin == .receiver && iss.affectedSenders == [rawSource publisher]
  | _ => false
#guard match checkChannel badPeerChannel with
  | .error (.receivingPlanRefused iss) =>
      iss.receivingRole == "protected-topic-receiver" &&
        iss.sendingRole == some "publisher" && iss.problem == .localityConflict
  | _ => false
#guard match installChecked badAccessPlatform { pkg with memory := badAccessMemory }
    { pkg with memory := badAccessMemory } (some .locked) 1 with
  | .error (.accessRefused 8 (some .qm) (some .b)) => true
  | _ => false
#guard match reinstallChecked platform pkg pkg (some .locked) active with
  | .error (.reinstallNotQuiescent false) => true
  | _ => false
#guard match reinstallChecked platform pkg pkg (some .locked) pullStale.next with
  | .error (.reinstallNotQuiescent true) => true
  | _ => false
#guard (reinstallChecked platform pkg pkg (some .locked) done).isOk

-- bounded raw metadata work across both acceptance and refusal paths.
private def validTraceparent : String :=
  "00-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01"
private def oversizedMeta : Envelope :=
  { good with attributes :=
      { good.attributes with traceparent := some (String.ofList (List.replicate 200 'a')) } }
private def shortMeta : Envelope := good
private def longerMeta : Envelope :=
  { good with attributes := { good.attributes with traceparent := some validTraceparent } }

#guard preflight channel oversizedMeta = some .oversized
#guard (stepTimely pushPkg base (push oversizedMeta (some 15))).refusal = some .oversized
#guard (stepTimely pushPkg base (push oversizedMeta (some 15))).cost =
  charge pushPkg.costs ⟨0, 0, 0⟩
#guard (stepTimely pushPkg base (push shortMeta (some 15))).cost <
  (stepTimely pushPkg base (push longerMeta (some 15))).cost
#guard (stepTimely pushPkg base (push longerMeta (some 15))).cost ≤ worst pushPkg
#guard (stepTimely pushPkg base (push shortMeta (some 16))).refusal = some .expired
#guard (stepTimely pushPkg base (push longerMeta (some 16))).refusal = some .expired
#guard (stepTimely pushPkg base (push shortMeta (some 16))).cost <
  (stepTimely pushPkg base (push longerMeta (some 16))).cost
#guard (stepTimely pushPkg base (push longerMeta (some 16))).cost ≤ worst pushPkg

/-! ## Additional safety checks -/

-- Strict-build lock refuses Off, Report, and Enforce across install and installChecked,
-- while admitting Locked and none.
#guard [Mode.off, .report, .enforce].all fun m =>
  (install platform pkg pkg (some m) 1).isNone &&
    match installChecked platform pkg pkg (some m) 1 with
    | .error (.modeRefused .lockConflict) => true
    | _ => false

-- Join and immediate restart are not adoptions. A genuine run adoption counts.
private def joined : History := recordStamp {} ⟨42, 4⟩
private def restarted : History := recordStamp joined ⟨43, 1⟩
example : joined.neverArrived = {} ∧ joined.adoption = none := by decide
#guard restarted.undelivered = .exact 0 && restarted.neverArrived = {} &&
  restarted.adoption.isNone && restarted.resyncs = .exact 0
private def recovered : History := runOf joined 40 [0, 1, 2]
#guard recovered.resyncs = .exact 1 && recovered.adoption.any (fun a =>
  a.undelivered == .exact 2 && a.missing == .exact 0)
#guard recovered.undelivered = .exact 2 && recovered.neverArrived = {}

-- At limit one, a single predecessor makes the missing figure one below saturation.
private def recordOne (h : History) (s : Stamp) := remember h s (replay true 1 h.ref s)
private def edgeAdoption := recordOne (recordOne joined ⟨40, 2^32 - 2⟩) ⟨40, 2^32 - 1⟩
#guard edgeAdoption.adoption == some ⟨⟨40, 2^32 - 1⟩, .saturated, .exact (2^32 - 2)⟩ &&
  edgeAdoption.undelivered == .saturated && edgeAdoption.neverArrived == { value := 2^32 - 2 }
#guard
  let next := recordOne edgeAdoption ⟨43, 0⟩
  next.restarts == .exact 1 && next.resyncs == .exact 1 &&
    next.adoption == edgeAdoption.adoption && next.undelivered == edgeAdoption.undelivered &&
    next.neverArrived == edgeAdoption.neverArrived
-- Losing a duplicate leaves proof of that counter. Losing its only copy does not.
#guard
  let h := recordStamp joined ⟨40, 0⟩
  let dup := runOf (contend h ⟨40, 0⟩) 40 [2, 3]
  let lost := runOf (contend h ⟨40, 1⟩) 40 [2, 3]
  dup.adoption == some ⟨⟨40, 3⟩, .exact 3, .exact 1⟩ &&
    lost.adoption == some ⟨⟨40, 3⟩, .exact 3, .unknown⟩ && lost.neverArrived.incomplete

-- Text is charged by UTF-8 bytes, so the 180-byte string hits the size gate.
private def utf : String := String.ofList (List.replicate 60 '海')
private def multi : Envelope := { good with attributes := { attrs with traceparent := some utf } }
#guard utf.utf8ByteSize = 180 && multi.metadataWorkBytes = 197
#guard preflight channel multi = some .oversized
#guard (stepTimely pkg { instanceId := 1 }
  (.offer 8 multi (some 10) ⟨10, 1, 0⟩)).next.binding.queued.isNone

-- Shared peer-death and peer-restart work with a heap-class-none route.
#guard inlinePermitted true true true (.peerFailureSharedHeapNone .peerDeath) == false
#guard inlinePermitted true true false (.peerFailureSharedHeapNone .peerDeath) == true
#guard mustHandoffToReleaseService true true (.peerFailureSharedHeapNone .peerDeath) == true
#guard inlinePermitted true true true (.peerFailureSharedHeapNone .peerRestart) == false
#guard inlinePermitted true true false (.peerFailureSharedHeapNone .peerRestart) == true
#guard mustHandoffToReleaseService true true (.peerFailureSharedHeapNone .peerRestart) == true
#guard selectEndingPath false false true (.peerFailureSharedHeapNone .peerDeath) ==
  .laterSameRouteOp
#guard selectEndingPath false true false (.peerFailureSharedHeapNone .peerDeath) ==
  .laterSameRouteOp
#guard selectEndingPath false false true (.peerFailureSharedHeapNone .peerRestart) ==
  .laterSameRouteOp
#guard selectEndingPath false true false (.peerFailureSharedHeapNone .peerRestart) ==
  .laterSameRouteOp
#guard selectEndingPath false false true .eligible == .inlinePath
#guard selectEndingPath true true true (.peerFailureSharedHeapNone .peerDeath) == .releaseService
#guard selectEndingPath true true false (.peerFailureSharedHeapNone .peerDeath) == .inlinePath
#guard selectEndingPath true true true (.peerFailureSharedHeapNone .peerRestart) == .releaseService
#guard selectEndingPath true true false (.peerFailureSharedHeapNone .peerRestart) == .inlinePath
#guard asyncCompositionAdmitted [.mandatoryReleaseService .leaseDrop true] false == false
#guard asyncCompositionAdmitted [.mandatoryReleaseService .nonDropTransition true] false == false
#guard asyncCompositionAdmitted [.mandatoryReleaseService .nonDropTransition true] true == true

-- Bounded wait loop passes and time-only transition.
private def waitStart : WaitLoop := { deadline := 10, wakeLimit := 2 }
private def switching : List WaitEvent :=
  [.check 1 false, .wake 2 false, .wake 3 false, .wake 4 false]
private def waitFlood : List WaitEvent :=
  switching ++ [.signal, .signal, .signal, .timerResume 11 false]
private def waitRes := runWait waitStart waitFlood
#guard admittedWaitTrace waitStart waitFlood && passRechecks waitStart waitFlood == 5 &&
  waitRes.passes == 5 && waitRes.stage == .done .expired
private def waitPeer := switching ++ [.signal, .peerDeath 6]
#guard admittedWaitTrace waitStart waitPeer &&
  (runWait waitStart waitPeer).passes == 4 &&
  (runWait waitStart waitPeer).stage == .done .peerDead
private def waitAtD := runWait waitStart [.check 10 false, .check 10 true]
#guard waitAtD.stage == .done .ready && waitAtD.finalizationSteps == 1

-- Filtered signals consume no pass. A wake is an actual recheck.
private def switched := runWait waitStart switching
#guard switched.stage == .timeOnly && admittedWaitStep switched .signal &&
  stepWait switched .signal == switched && !admittedWaitStep switched (.wake 9 false)
#guard [WaitEvent.wake 10 false, .check 10 false, .timerResume 10 false].all fun e =>
  let atD := stepWait switched e
  admittedWaitStep switched e && atD.passes == 5 && atD.stage == .atDeadline &&
    !admittedWaitStep atD (.check 10 false) &&
    (stepWait atD (.sendFail 10)).stage == .done .sendFailed
#guard [WaitEvent.wake 11 false, .check 11 false, .timerResume 11 false].all fun e =>
  let lateStep := stepWait switched e
  admittedWaitStep switched e && lateStep.passes == 5 && lateStep.stage == .done .expired

-- A rollback on this monotonic clock expires a pending wait before a ready result.
-- A wall adjustment is permitted. An earlier commitment survives a subsequent rollback.
#guard (stepWait switched (.wake 3 true)).stage == .done .expired
#guard (stepWait { switched with clock.kind := .wall } (.wake 3 true)).stage == .done .ready
#guard (stepWait waitAtD (.check 9 false)).stage == .done .ready
#guard switched.clock.adopt 1 9 == switched.clock

-- Fifty interruptions leave the time-only resumption available. Readiness at 9 suffices.
private def waitIntr : List WaitEvent :=
  switching ++ (List.range 50).map (fun i => WaitEvent.timerInterrupt (5 + i % 4)) ++
    [.wake 9 true]
#guard admittedWaitTrace waitStart waitIntr && passRechecks waitStart waitIntr == 5 &&
  (runWait waitStart waitIntr).passes == 5 && (runWait waitStart waitIntr).stage == .done .ready
#guard (runWait { deadline := 10, wakeLimit := 0 }
  [.check 0 false, .wake 1 false, .wake 9 true]).stage == .done .ready
#guard (runWait { deadline := 10, wakeLimit := 0 }
  [.check 0 false, .wake 1 false, .wake 11 true]).stage == .done .expired

#guard (admitWait
  { wakeLimit := 2, absorbsInterruptions := false, boundedFinalization := true } 10).isNone
#guard (admitWait
  { wakeLimit := 2, absorbsInterruptions := true, boundedFinalization := false } 10).isNone
#guard (admitWait { wakeLimit := 2, absorbsInterruptions := true } 10).isNone
#guard (admitWait { wakeLimit := 2, absorbsInterruptions := true, boundedFinalization := true }
  10) == some waitStart

-- On successful clock reads, early false timer returns cost no pass or premature expiry.
private def waitEarlyResume : WaitLoop :=
  runWait { deadline := 10, wakeLimit := 1 }
    [ .check 1 false, .wake 2 false, .wake 3 false,
      .timerResume 5 false, .timerResume 8 false, .timerResume 10 true ]
#guard waitEarlyResume.passes == 4 && waitEarlyResume.stage == .done .ready

-- E2E admission trace short-circuits at `[.preflight, .ttl]` on an
-- expired push offer (never entering `.protection`), while a timely arrival enters all three.
#guard pushCheckTrace channel good (some 15) == (none, [.preflight, .ttl, .protection]) &&
  pushCheckTrace channel good (some 16) == (some .expired, [.preflight, .ttl])

-- Independent configured authorities are enforced on empty-authority
-- sources; unconfiguring the receiver authority triggers `.authorityMismatch` separately from
-- `.localityConflict`.
#guard !(channelReady { localPublisher with receiverConfigured := .unconfigured }) &&
  match checkChannel { localPublisher with receiverConfigured := .unconfigured } with
  | .error (.receivingPlanRefused iss) => iss.problem == .authorityMismatch
  | _ => false

end Examples

/-! ## Pull timing and rejection traces

The fixtures exercise pending credits and delayed reports, driven by `stepTimely`. -/
namespace HammerFixB

/-- Pull receiver timing configuration (`latency = 24`, `deadline = 1024`). -/
def timing : Timing :=
  { clock := ⟨1, 65535⟩, binding := .pull true, deadline := 1024, latency := 24,
    resolution := 2, publication := some 10 }

/-- Fitted reaction budget for the pull receiver. -/
def budget : Budget :=
  { period := 980, jitter := 20, readDelay := 20, reaction := 30,
    routeLimit := 1134, ftti := 1134 }

/-- Dependency path helper. -/
def depPath (op : Operation) (i : Nat) : Path :=
  { operation := op, worker := i, dispatch := i + 1, wake := i + 2,
    callback := i + 3, atomic := i + 4, waitsFor := none }

/-- Valid dependency graph covering two owner slots (`index := 0` and `index := 1`). -/
def graph : Graph :=
  { edges := [(54, 75), (75, 76)], named := [76],
    paths := [depPath .traffic 10, depPath .arrival 20, depPath .deadline 30, depPath .health 40,
      depPath .send 100, depPath .drop 110, depPath .handoff 120, depPath .expiry 130,
      depPath .peerFailure 140, depPath .capacity 150,
      { depPath (.release .element) 50 with waitsFor := some 76 },
      depPath (.release .binding) 60,
      { depPath (.release .element) 80 with index := 1 },
      { depPath (.release .binding) 90 with index := 1 }] }

/-- Memory isolation record. -/
def memory : Access :=
  { transport := 1, level := some .b, writer := some .qm, readerRegion := 21,
    peerRegion := 22, immutable := true, protectedCopy := true, serviceWriters := [8] }

/-- Declared publisher UUri. -/
def publisher : UPProtocol.Basics.UUri :=
  { authorityName := "publisher.example", typeId := 0x1234, instanceId := 1,
    major := 1, resourceId := 0x8001 }

/-- Local format assignment. -/
def formats : Formats := ⟨0xf001, 0xf002, 0xf003, [0xf004], true⟩

/-- Protected topic channel. -/
def channel : Channel :=
  { source := publisher, resource := 0x8001, locality := .explicitNone, peer := .explicitNone,
    dataId := 0x75B13AE9, maxInner := 8, formats, increasing := true, limit := 2 }

/-- Qualified pull receiver package. -/
def pkg : Package :=
  { id := 7, revision := 2, imageRevision := 14, locked := true, provider := 4, epoch := 42,
    writer := 8, context := 6, routeKey := 19, channel, timing, budget, slots := 2, graph, memory,
    costs := { dispatch := 4, fixed := 6, slot := 2, perByte := 1 } }

/-- Platform boundaries admitting serials `≥ 1`. -/
def platform : Boundaries :=
  { fresh := fun region n => decide (region = 21 ∧ n ≥ 1),
    transport := fun ctx a => decide (ctx = 6 ∧ a = memory),
    placed := fun region n size => decide (region = 21 ∧ n = 2 ∧ size = 40),
    execution := fun ctx c => decide (ctx = 6 ∧ c = pkg.costs) }

/-- Minimal raw envelope accepted at pull enqueue boundary (within `32 + maxInner`). -/
def rawEnvelope : Envelope :=
  { attributes := { kind := .publish, source := some publisher },
    metadataBytes := 0, payload := none }

/-- The installed receiver at serial `1`. -/
def rx0 : Receiver pkg := { instanceId := 1 }

#guard (install platform pkg pkg (some .locked) 1).isSome

/-- Pull offer at `actual = 10` (occurrence `0`). -/
def rxAfterOffer : Receiver pkg :=
  (stepTimely pkg rx0 (.offer pkg.writer rawEnvelope none ⟨10, 1, 0⟩)).next

/-- A service tick at `30` runs before occurrence `0` is reported. -/
def rxAfterService30 : Receiver pkg :=
  (stepTimely pkg rxAfterOffer (.observe (.service 30))).next

/-- Strictly timely report of occurrence `0` (`recorded = 20 ≤ 10 + 24`). -/
def timelyReport20 : QueueReport :=
  { actual := 10, recorded := 20, instanceId := 1, occurrence := 0 }

/-- The completed take at `35` drains the queue and frees every owner cell. -/
def rxB : Receiver pkg :=
  (stepTimely pkg rxAfterOffer (.received 0 35 none false)).next

/-- A second offer at `35` (dropped as newest) advances the queue boundary to `35`. -/
def rxC : Receiver pkg :=
  (stepTimely pkg rxAfterOffer (.offer pkg.writer rawEnvelope none ⟨35, 1, 1⟩)).next

private theorem rx_facts :
    rxB.instanceId = 1 ∧ rxB.binding.acquired = 1 ∧ rxB.pendingReport 0 = some 10 ∧
    rxB.monitor.origin = 0 ∧ rxB.monitor.now = 35 ∧ rxB.monitor.serial = 0 ∧
    rxB.binding.queued = none ∧
    (List.range pkg.slots).all (fun i => (rxB.cells i).stage == .free) = true ∧
    rxC.instanceId = 1 ∧ rxC.binding.acquired = 2 ∧ rxC.pendingReport 0 = some 10 ∧
    rxC.monitor.origin = 0 ∧ rxC.lastBoundary = 35 := by
  decide +kernel

/-- After the interleaved service tick the timely report is
accepted, spends its credit and advances the gap serial to the acquisition count. -/
theorem h3_01_prongA_blocked :
    let out := stepTimely pkg rxAfterService30 (.report timelyReport20)
    out.refusal = none ∧ out.next.monitor.serial = 1 ∧ out.next.binding.acquired = 1 ∧
    out.next.pendingReport 0 = none ∧ out.next.monitor.now = 30 ∧
    out.next.monitor.origin = 20 := by
  decide +kernel

/-- Every stamp-valid report of occurrence `0` on this installation is accepted on `s`. -/
private theorem occ0_accepted (s : Receiver pkg) (inst : s.instanceId = 1)
    (acq : 0 < s.binding.acquired) (pend : s.pendingReport 0 = some 10)
    (origin : s.monitor.origin = 0) (a : QueueReport) (hi : a.instanceId = 1)
    (ho : a.occurrence = 0) (ha : a.actual = 10) (stamp : a.actual ≤ a.recorded) :
    reportAccepted pkg s a = true := by
  refine (reportAccepted_iff pkg s a).2 ⟨?_, stamp, .inl (by omega)⟩
  have pull : pkg.timing.binding = .pull true := rfl
  simp [freshCredit, pull, inst, hi, ho, ha, acq, pend]

/-- On the drained state every stamp-valid report of
occurrence `0`, timely or late, is accepted, and after it same-backing reinstallation is exactly
a fresh installation at serial `2` (which succeeds, by the evaluated guard below). -/
theorem h3_01_prongB_blocked :
    (∀ a : QueueReport, a.instanceId = 1 → a.occurrence = 0 → a.actual = 10 →
      a.actual ≤ a.recorded → reportAccepted pkg rxB a = true) ∧
    reinstall platform pkg pkg (some .locked)
      (stepTimely pkg rxB (.report timelyReport20)).next =
      install platform pkg pkg (some .locked) 2 := by
  obtain ⟨i, acq, pend, orig, _, ser, q, free, _⟩ := rx_facts
  refine ⟨fun a hi ho ha hs => occ0_accepted rxB i (by omega) pend orig a hi ho ha hs, ?_⟩
  · have ok := occ0_accepted rxB i (by omega) pend orig timelyReport20 rfl rfl rfl (by decide)
    have r := (stepTimely_report_reinstall platform pkg pkg (some .locked) rxB timelyReport20
      ok q free (by omega)).1
    rw [r, i]

-- The fresh installation at serial `2` succeeds, so the drained receiver is not deadlocked.
#guard (install platform pkg pkg (some .locked) 2).isSome &&
  (reinstall platform pkg pkg (some .locked)
    (stepTimely pkg rxB (.report timelyReport20)).next).isSome

/-- The later queue boundary at `35` allows
any stamp-valid report of occurrence `0`; both credits are then spent in emission order and the
gap serial reaches the acquisition count. -/
theorem h3_01_prongC_blocked :
    (∀ a : QueueReport, a.instanceId = 1 → a.occurrence = 0 → a.actual = 10 →
      a.actual ≤ a.recorded → reportAccepted pkg rxC a = true) ∧
    (let r0 := (stepTimely pkg rxC (.report timelyReport20)).next
     let r1 := (stepTimely pkg r0 (.report ⟨⟨35, 36⟩, 1, 1⟩)).next
     r1.monitor.serial = 2 ∧ r1.binding.acquired = 2 ∧ r1.pendingReport 0 = none ∧
       r1.pendingReport 1 = none) := by
  obtain ⟨_, _, _, _, _, _, _, _, i, acq, pend, orig, _⟩ := rx_facts
  exact ⟨fun a hi ho ha hs => occ0_accepted rxC i (by omega) pend orig a hi ho ha hs,
    by decide +kernel⟩

/-- Emission order is still enforced: a report stamped before the last recorded emission is
refused as `.arrivalReport` and spends nothing. -/
theorem h3_01_emission_order_kept :
    let r0 := (stepTimely pkg rxC (.report timelyReport20)).next
    let late := stepTimely pkg r0 (.report ⟨⟨35, 19⟩, 1, 1⟩)
    late.refusal = some .arrivalReport ∧ late.next.pendingReport 1 = some 35 ∧
      late.next.monitor = r0.monitor := by
  decide +kernel

-- Nonzero startup entry clocks (`t0 ∈ {0, 1e3, 1e9, 1.8e12}`): `install`, `installChecked`,
-- and `reinstallChecked` initialize `monitor`, `lastBoundary`, and `lastActual` at `t0`, so a
-- timely offer + service at `t0 + 10` records zero spurious misses.
private def nonzeroEpochs : List Nat := [0, 1000, 1000000000, 1800000000000]

#guard nonzeroEpochs.all fun t0 =>
  match installChecked platform pkg pkg (some .locked) 1 t0 with
  | .ok r0 =>
    let offered := (stepTimely pkg r0 (.offer pkg.writer rawEnvelope none ⟨t0 + 10, 1, 0⟩)).next
    let serviced := (stepTimely pkg offered (.observe (.service (t0 + 10)))).next
    r0.monitor == enterMonitor t0 && r0.lastBoundary == t0 && r0.lastActual == t0 &&
      serviced.monitor.count.value == 0 && serviced.lastBoundary == t0 + 10 &&
      (reinstallChecked platform pkg pkg (some .locked) r0 (t0 + 50)).toOption.any fun r1 =>
        r1.instanceId == 2 && r1.monitor.origin == t0 + 50 && r1.lastActual == t0 + 50
  | .error _ => false

end HammerFixB

end UPProtocol.Safety
