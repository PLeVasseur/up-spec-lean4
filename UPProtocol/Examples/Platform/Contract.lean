import UPProtocol.Thm.Platform.Contract
import UPProtocol.Thm.Platform.Arch
import UPProtocol.Thm.Platform.Clock
import UPProtocol.Thm.Platform.Entropy
import UPProtocol.Thm.Platform.Memory
import UPProtocol.Thm.Platform.Ordering
import UPProtocol.Thm.Platform.Dma
import UPProtocol.Examples.Safety

/-!
# Executable installation witnesses

Illustrative inputs for eight installations in five families. No hardware claim follows.
The binding below is a mathematical example over the existing receiver fixture.
-/
namespace UPProtocol.Platform.Examples

open Safety.HammerFixB

/-- Small Cortex-M/R configuration without a page claim. -/
def demo32 : TargetParams := ⟨.bits32, .littleEndian, none, some 64, 64, true, false, 4096⟩

/-- Separate local-memory configuration. -/
def aurix : TargetParams := ⟨.bits32, .littleEndian, none, some 32, 128, true, false, 8192⟩

/-- AArch64 RTOS configuration. -/
def qnx : TargetParams :=
  ⟨.bits64, .littleEndian, some 4096, some 128, 256, true, true, 16384⟩

/-- POSIX x86-64 configuration. -/
def linux : TargetParams :=
  ⟨.bits64, .littleEndian, some 4096, some 64, 4096, true, true, 65536⟩

/-- PowerPC32 configuration. -/
def powerPC : TargetParams := ⟨.bits32, .bigEndian, none, some 32, 64, true, false, 8192⟩

/-- s390x configuration. -/
def s390x : TargetParams :=
  ⟨.bits64, .bigEndian, some 4096, some 256, 4096, true, true, 65536⟩

/-- Read-only, two-slot receiver. -/
def rx : Region := ⟨13, 21, 1, .rx, 0, 8192, 128, 64, 2, 64⟩

/-- The two-slot arena separates physical cache lines on the 128-byte QNX target. -/
def targetRx (t : TargetParams) : Region :=
  let stride := max rx.stride (t.cacheLineBytes.getD 1)
  { rx with stride, bytes := stride * rx.slots }

/-- One receiver publication. -/
def key : OrderScope := ⟨1, (8, 0, 1, 42), 13, 0, 0, 3⟩

/-- The same slot covers two lines on the 32-byte line targets. -/
def publicationKey (t : TargetParams) : OrderScope :=
  { key with last := 63 / t.cacheLineBytes.getD 1 }

/-- The safety package's monitor source. -/
def ticks : ClockSource := ⟨4, 1, ⟨1, 65535⟩, 65535⟩

/-- One millisecond per wall tick. -/
def wall : ClockSource := ⟨7, 1, ⟨1000000, 65535⟩, 65535⟩

/-- Fixture mapped to serial 1 of the existing package. -/
def site (id : ProfileId) (t : TargetParams) : PlatformContract :=
  { profile := id, target := t, installation := 1, imageRevision := 14
    registryRevision := 2, native := pkg.channel.formats.native, capacityId := 17
    clock := fun d => if d = .monitorTicks then some ticks else none
    entropy := fun u => if u = .wireStart then some (5, 1) else none
    region := fun k => if k = 21 then some (targetRx t) else none }

/-- The field layout has an eight-byte payload and an alignment-rounded extent. -/
def descriptor (t : TargetParams) : NativeAbiDescriptor :=
  ⟨41, 61443, 305419896, 77, 1, t.width, t.endian, [0, 4], 64, 64⟩

/-- A sealed reader with an independent, closed prior generation. -/
def request (id : ProfileId) (t : TargetParams) : Requirements :=
  { family := id, target := t, descriptor := descriptor t, registry := [descriptor t]
    capacity := 17, stack := 2048, key := 21, mapping := targetRx t, extent := 64, grant := 64
    clocks := [(.monitorTicks, ticks)], draws := [(.wireStart, 5, 1)], path := .sealed 0
    scope := publicationKey t
    publication := [(publicationKey t, .cpuRelease), (publicationKey t, .cpuAcquire)]
    dma := none, previous := ⟨0, true, 0⟩, serial := 1, image := 14, revision := 2 }

/-- An admitted configuration passed the factory and the separate setup checks. -/
def admissible (id : ProfileId) (t : TargetParams) : Prop :=
  bindProfile id (site id t) = some (site id t) ∧
    admitPlatform (request id t) (site id t) = none

/-- Cortex-M/R admission. -/
theorem cortex_admitted : admissible .cortexMR32 demo32 := ⟨rfl, rfl⟩

/-- TriCore admission. -/
theorem aurix_admitted : admissible .tricoreAurix aurix := ⟨rfl, rfl⟩

/-- AArch64 admission. -/
theorem qnx_admitted : admissible .aarch64RtosQnx qnx := ⟨rfl, rfl⟩

/-- POSIX admission. -/
theorem linux_admitted : admissible .linuxPosix64 linux := ⟨rfl, rfl⟩

/-- The two big-endian widths have distinct witnesses. -/
theorem big_admitted : admissible .bigEndian powerPC ∧ admissible .bigEndian s390x :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- Concrete trial handler for the selected receiver. -/
def trials (r : Requirements) (xs : List Cut) : Trial → Observation
  | .clock d sample => .scalar (sample? d ticks sample)
  | .draw u sample => .scalar (draw? u 5 1 sample)
  | .view l => .access (packageView pkg r l)
  | .publish trace => .access (published r.scope trace)
  | .device s a => .device (r.dma.bind fun p => dmaStep p s a)
  | .restart f d n => .recovered (restart? r.serial (ownerRun (.idle 0) xs) f d n)

/-- Prefix-indexed, fully defined owner observations. -/
def model (id : ProfileId) (t : TargetParams) : EvidenceModel :=
  { site := site id t, package := pkg, actual := pkg, requirements := request id t
    initial := 0, owner := ownerRun (.idle 0), observe := trials (request id t) }

/-- A spent sender sequence with both the notification and return discharged. -/
def returned : Receipt := ⟨⟨8, 0, 1, 42⟩, .delivered [], .committed, [], false, 0, 43, 0, 0⟩

/-- The caller has disappeared, but one physical return is still outstanding. -/
def owing : List Cut :=
  [.reserve ⟨8, 0, 1, 42⟩ 1, .decide (.delivered []), .wakeReturned, .forget]

/-- Both outcomes of every enabled capability are inhabited. -/
theorem model_assumptions (id : ProfileId) (t : TargetParams) (h : admissible id t) :
    PlatformAssumptions (site id t) (model id t) := by
  have hm := (bound_site _ _ _ h.1).1
  constructor
  · exact ⟨hm, rfl, rfl, rfl, rfl, rfl, by change 2 ≤ 2; exact Nat.le_refl _,
      by change 0 < 2; decide, by change 32 + 8 ≤ 64; decide,
      ⟨ticks, by simp [model, request],
      rfl, rfl⟩, h.2⟩
  · constructor
    · intro d c hc
      simp [model, request] at hc
      obtain ⟨rfl, rfl⟩ := hc
      exact ⟨rfl, fun _ _ => rfl, ⟨⟨.monitorTicks, 4, 1, some 5⟩, 5, rfl⟩,
        ⟨⟨.monitorTicks, 4, 1, none⟩, rfl⟩⟩
    · intro u sid gen hu
      simp [model, request] at hu
      obtain ⟨rfl, rfl, rfl⟩ := hu
      exact ⟨rfl, fun _ _ => rfl, ⟨⟨5, 1, .wireStart, some 1⟩, 1, rfl⟩,
        ⟨⟨5, 1, .wireStart, none⟩, rfl⟩⟩
  · refine ⟨rfl, rfl, ?_, fun _ _ => rfl, ?_⟩
    · intro xs a
      simp [model, ownerRun]
    · intro b
      cases b
      · refine ⟨⟨13, 21, 1, 0, 0, true, 1, 0, 0, 0, false⟩, ?_⟩
        simp [model, trials, packageView, request, stableView, targetRx, rx, publicationKey, key]
      · refine ⟨⟨13, 21, 1, 0, 64, true, 1, 0, 0, 0, false⟩, ?_⟩
        simp [model, trials, packageView, request, stableView, targetRx, rx, publicationKey, key]
        <;> simp [pkg] <;> omega
  · refine ⟨rfl, fun _ _ => rfl, ?_, ?_⟩
    · intro b
      cases b
      · exact ⟨[], rfl⟩
      · refine ⟨[(publicationKey t, .cpuRelease), (publicationKey t, .cpuAcquire)], ?_⟩
        simp [model, request, trials, published, ordered, publicationKey, key]
    · simp [model, request]
  · exact ⟨fun _ _ _ _ => rfl,
      ⟨owing ++ [.returned], ⟨1, true, 0⟩, some ⟨1, 43, 0⟩, 2, ⟨2, 43, 0⟩, rfl⟩,
      ⟨owing ++ [.returned], ⟨1, true, 0⟩, 2, rfl, rfl⟩⟩

/-- Eligibility holds for the locked package revision under the platform assumptions. -/
theorem example_release (id : ProfileId) (t : TargetParams) (h : admissible id t) :
    releaseEligible (site id t) (model id t) (some .locked) :=
  ⟨rfl, rfl, model_assumptions id t h⟩

/-- Canonical route input bytes for the existing package. -/
def vector : Wires.Bytes :=
  [85, 80, 45, 69, 50, 69, 45, 68, 65, 84, 65, 45, 73, 68, 0, 1, 1, 17, 112,
    117, 98, 108, 105, 115, 104, 101, 114, 46, 101, 120, 97, 109, 112, 108, 101, 18,
    52, 0, 1, 1, 128, 1, 128, 1, 0]

/-- The fixture encodes this exact authority and topic. -/
theorem tuple_exact :
    Wires.E2E.tuple (Safety.publisherRelation pkg.channel).key
      (Safety.publisherRelation pkg.channel).sender = some vector := by cbv

/-- The existing derivation returns the declared Data-ID. -/
theorem id_exact :
    Wires.E2E.deriveID (Safety.publisherRelation pkg.channel).key
      (Safety.publisherRelation pkg.channel).sender = some pkg.channel.dataId.toNat := by
  unfold Wires.E2E.deriveID
  rw [tuple_exact]
  decide +kernel

/-- The complete receiving plan enables its single publisher. -/
theorem route_exact :
    Wires.E2E.configureRoute (Safety.channelPlan pkg.channel) =
      some [pkg.channel.dataId.toNat] := by
  have eq : Wires.E2E.validate (Safety.channelPlan pkg.channel) =
      .ok [pkg.channel.dataId.toNat] := by
    change Wires.E2E.collectIDs (Safety.channelPlan pkg.channel) [] []
      [Safety.publisherRelation pkg.channel] = _
    rw [Wires.E2E.collectIDs]
    unfold Wires.E2E.checkRelation
    rw [id_exact]
    rfl
  unfold Wires.E2E.configureRoute Wires.E2E.enable
  split <;> simp_all [Except.toOption]

/-- The fixture reaches the original installer, with no new boundary override. -/
theorem example_install (id : ProfileId) (t : TargetParams) (h : admissible id t) :
    platformInstalled (site id t) (model id t) platform (some .locked) rx0 := by
  refine ⟨?_, h.2, example_release id t h⟩
  change Safety.installChecked platform pkg pkg (some .locked) 1 = .ok rx0
  have equality := Safety.install_checked_to_option platform pkg pkg (some .locked) 1
  have result : Safety.install platform pkg pkg (some .locked) 1 = some rx0 := by
    have valid : Safety.channelReady pkg.channel = true := by
      rw [Safety.channel_ready_iff_ok]
      refine ⟨by decide +kernel, ?_, ?_, by decide, by decide, by decide, rfl⟩
      · cbv
      · exact route_exact
    have qual : Safety.qualified pkg = true := by
      unfold Safety.qualified
      rw [valid]
      decide +kernel
    have fresh : platform.fresh pkg.memory.readerRegion 1 = true := by rfl
    have checks : Safety.boundaryChecks pkg platform = true := by rfl
    have sel : (Safety.selectMode pkg.locked (some .locked)).isSome = true := by rfl
    simp [Safety.install, qual, fresh, checks, sel, rx0]
  rw [result] at equality
  cases step : Safety.installChecked platform pkg pkg (some .locked) 1 <;>
    rw [step] at equality <;> simp_all [Except.toOption]

/-- Any non-`.locked` mode request is rejected against the locked package. -/
theorem example_install_rejects_unlocked (id : ProfileId) (t : TargetParams)
    (m : Safety.Mode) (hm : m ≠ .locked) :
    ¬ platformInstalled (site id t) (model id t) platform (some m) rx0 :=
  installed_refuses_unlocked_on_locked _ _ _ m _ 0 rfl hm

/-- A canonical little-endian endpoint. -/
def mcu : PlatformContract := site .cortexMR32 demo32

/-- Reviewed requirements of the example endpoint. -/
def req : Requirements := request .cortexMR32 demo32

/-- A singleton registry can still carry the wrong channel identifier. -/
def reencoded (n : Nat) : Requirements :=
  let d := { req.descriptor with encoding := n }
  { req with descriptor := d, registry := [d] }

#guard admitPlatform { request .aarch64RtosQnx qnx with mapping := rx }
  { site .aarch64RtosQnx qnx with region := fun _ => some rx } == some .capacityPlacement
#guard admitPlatform req { mcu with entropy := fun _ => none } == some .sources
#guard admitPlatform req { mcu with installation := 2 } == some .capacityPlacement
#guard admitPlatform (reencoded 61441) mcu == some .targetAbi
#guard admitPlatform (reencoded 65536) mcu == some .targetAbi
#guard !nativeAbi demo32 (reencoded 65536).registry (reencoded 65536).descriptor
#guard admitPlatform { req with descriptor := descriptor powerPC } mcu == some .targetAbi
#guard admitPlatform { req with capacity := 99 } mcu == some .capacityPlacement
#guard admitPlatform req { mcu with clock := fun _ => none } == some .sources
#guard admitPlatform { req with path := .sealed 1 } mcu == some .pathExclusion
#guard admitPlatform { req with publication := [] } mcu == some .orderingDma
#guard admitPlatform { req with previous := ⟨0, true, 1⟩ } mcu == some .teardownRecovery
#guard admitPlatform { req with revision := 3 } mcu == some .evidenceIdentity

/-- Keep both tables in agreement so only the range can cause refusal. -/
def rangeProbe (limit : Nat) : Option PlatformRefusal :=
  let c := { ticks with maxReading := limit }
  admitPlatform { req with clocks := [(.monitorTicks, c)] }
    { mcu with clock := fun d => if d = .monitorTicks then some c else none }

#guard rangeProbe 0 == some .sources
#guard rangeProbe 65534 == some .sources
#guard rangeProbe 65535 == none

/-- The second slot is published on line 1, so all 128 bytes must be initialized. -/
def second : Requirements :=
  let k : OrderScope := ⟨1, (8, 1, 1, 42), 13, 1, 1, 3⟩
  { req with scope := k, publication := [(k, .cpuRelease), (k, .cpuAcquire)] }

/-- One reader holds the second slot. -/
def loan : LeaseFacts := ⟨13, 21, 1, 1, 128, true, 1, 0, 0, 0, false⟩

#guard admitPlatform second mcu == none
#guard trials second [] (.view { loan with initialized := 64 }) == .access false
#guard trials second [] (.view { loan with initialized := 127 }) == .access false
#guard trials second [] (.view loan) == .access true
#guard trials second [] (.view { loan with backing := 14 }) == .access false
#guard trials second [] (.view { loan with generation := 2 }) == .access false
#guard trials second [] (.view { loan with slot := 0 }) == .access false
#guard trials second [] (.view { loan with mapping := 22 }) == .access false

/-- Storage for three slots, with the original two-cell package. -/
def arena : Region := { rx with slots := 3, bytes := 192 }

/-- The larger arena changes no service reservation. -/
def arenaSite : PlatformContract :=
  { mcu with region := fun k => if k = 21 then some arena else none }

/-- Publish the exactly corresponding 64-byte line in that mapping. -/
def arenaRequest (i : Nat) : Requirements :=
  let k : OrderScope := ⟨1, (8, i, 1, 42), 13, i, i, 3⟩
  { req with mapping := arena, scope := k, publication := [(k, .cpuRelease), (k, .cpuAcquire)] }

/-- Observe the same publication and the same installed two-slot receiver. -/
def arenaModel (i : Nat) : EvidenceModel :=
  { model .cortexMR32 demo32 with
    site := arenaSite, requirements := arenaRequest i, observe := trials (arenaRequest i) }

/-- The final slot fits the physical grant and its initialized prefix. -/
def spare : LeaseFacts := { loan with slot := 2, initialized := 192 }

#guard pkg.slots == 2 && arena.slots == 3
#guard admitPlatform (arenaRequest 1) arenaSite == none
#guard admitPlatform (arenaRequest 2) arenaSite == none
#guard stableView arena spare 2 64
#guard (arenaModel 1).observe [] (.view loan) == .access true
#guard (arenaModel 2).observe [] (.view spare) == .access false
#guard (Safety.takePlan pkg rx0 2 none false).error == some .pressure

/-- The second reserved slot is usable all the way through the checked installer. -/
theorem arena_installs :
    platformInstalled arenaSite (arenaModel 1) platform (some .locked) rx0 := by
  have base := model_assumptions _ _ cortex_admitted
  refine ⟨(example_install _ _ cortex_admitted).1, rfl, rfl, rfl, ?_⟩
  refine ⟨?_, base.observations, ?_, ?_, base.recovery⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, by change 2 ≤ 3; decide, by change 1 < 2; decide,
      by change 32 + 8 ≤ 64; decide, ⟨ticks, List.Mem.head _, rfl, rfl⟩, rfl⟩
  · refine ⟨rfl, rfl, base.custody.2.2.1, fun _ _ => rfl, ?_⟩
    intro b
    cases b
    · exact ⟨{ loan with initialized := 127 }, rfl⟩
    · exact ⟨loan, rfl⟩
  · refine ⟨rfl, fun _ _ => rfl, ?_, ?_⟩
    · intro b
      cases b
      · exact ⟨[], rfl⟩
      · exact ⟨(arenaRequest 1).publication, rfl⟩
    · intro plan h
      contradiction

/-- The spare publication cannot be installed, independently of the trial handler. -/
theorem arena_spare_rejected :
    ¬ platformInstalled arenaSite (arenaModel 2) platform (some .locked) rx0 := by
  intro h
  have bad := reserved_publication _ _ h.2.2.2.2.configuration.2
  exact Nat.lt_irrefl 2 bad

/-- The exact durable projection and fence for the example's attempt. -/
def restartTrial : Trial := .restart ⟨1, true, 0⟩ (some ⟨1, 43, 0⟩) 2

#guard ownerRun (.idle 0) owing == .settled { returned with physicalDebt := 1 }
#guard trials req owing restartTrial == .recovered none
#guard trials req [] restartTrial == .recovered none
#guard trials req [.reserve ⟨8, 0, 1, 42⟩ 1, .decide (.delivered []), .returned] restartTrial ==
  .recovered none
#guard ownerRun (.idle 0) (owing ++ [.returned]) == .settled returned
#guard trials req (owing ++ [.returned]) restartTrial == .recovered (some ⟨2, 43, 0⟩)
#guard trials req (owing ++ [.returned]) (.restart ⟨1, true, 1⟩ (some ⟨1, 43, 0⟩) 2) ==
  .recovered none
#guard trials { req with serial := 2 } (owing ++ [.returned]) restartTrial == .recovered none

/-- Two different 64-byte slots still alias a single 128-byte cache line. -/
theorem stride_alias :
    ¬ lineDisjoint { rx with bytes := 64 } { rx with offset := 64, bytes := 64 } 128 := by
  decide

/-- A 64-byte stride also fails the noncoherent admission check. -/
theorem stride_refused : placed qnx rx 64 128 64 = false := by decide

/-- The last byte fits a 32-bit address, but another byte would wrap. -/
theorem address_edge :
    fitsObject demo32 0xfffffff0 16 = true ∧ fitsObject demo32 0xfffffff0 17 = false := by
  decide

/-- Exact ingress geometry of the Speed route. -/
def speedLimits (t : TargetParams) : Transport.Iceoryx2.Limits :=
  iceLimits t { metadata := 128, payload := 8, alignment := 64, enclosingMax := some 256
                metadataRequired := true }

/-- A 40-byte header, 20 bytes of metadata, gap of 44 and eight-byte payload. -/
def speed : Transport.Iceoryx2.Frame :=
  { headerBase := 4096, base := 8192
    headerBytes := Transport.Iceoryx2.header .littleEndian ⟨20, 64, 8, 64⟩
    region := List.replicate 64 0 ++ [6, 4, 0, 0, 0, 0, 0, 0] ++ List.replicate 184 0 }

#guard Transport.Iceoryx2.checkedLayout (speedLimits demo32) 8192 256 ⟨20, 64, 8, 64⟩ == none
#guard Transport.Iceoryx2.checkedLayout (speedLimits demo32) 8193 256 ⟨20, 64, 8, 64⟩ ==
  some .mappedAddress

/-- A shorter capture isolates the exact end of its 24-byte tail. -/
def shortSpeed : Transport.Iceoryx2.Frame := { speed with region := speed.region.take 96 }

#guard canonicalFrame demo32 (speedLimits demo32) speed
#guard canonicalFrame demo32 (speedLimits demo32) { shortSpeed with headerBase := 8152 }
#guard canonicalFrame demo32 (speedLimits demo32) { shortSpeed with headerBase := 8288 }
#guard !canonicalFrame demo32 (speedLimits demo32) { speed with base := 8193 }
#guard !canonicalFrame demo32 (speedLimits demo32) { speed with base := 0 }
#guard !canonicalFrame demo32 (speedLimits demo32) { speed with headerBase := 0 }
#guard !canonicalFrame demo32 (speedLimits demo32) { shortSpeed with headerBase := 8184 }
#guard !canonicalFrame demo32 (speedLimits demo32) { shortSpeed with headerBase := 8192 }
#guard !canonicalFrame demo32 (speedLimits demo32) { shortSpeed with headerBase := 8248 }
#guard !canonicalFrame demo32 (speedLimits demo32) { shortSpeed with headerBase := 8256 }
#guard !canonicalFrame demo32 (speedLimits demo32) { shortSpeed with headerBase := 8280 }

-- The 256-byte capture or the 40-byte header may end exactly at the address ceiling.
#guard canonicalFrame demo32 (speedLimits demo32)
  { speed with base := 0xffffff00, headerBase := 0xfffffed8 }
#guard !canonicalFrame demo32 (speedLimits demo32)
  { speed with base := 0xffffff00, headerBase := 0xffffffd8 }
#guard canonicalFrame demo32 (speedLimits demo32) { speed with headerBase := 0xffffffd8 }
#guard !canonicalFrame demo32 (speedLimits demo32) { speed with headerBase := 0xffffffe0 }
#guard Transport.Iceoryx2.checkedCheck (speedLimits demo32) { speed with base := 0xffffff80 } ==
  none
#guard !canonicalFrame demo32 (speedLimits demo32) { speed with base := 0xffffff80 }
#guard !canonicalFrame demo32 (speedLimits demo32) { speed with base := 0xffffffc0 }
#guard !canonicalFrame demo32 { speedLimits demo32 with objectMax := 255 } speed
#guard !canonicalFrame demo32 (speedLimits demo32)
  { speed with region := speed.region.set 20 1 }
#guard !nativeAbi demo32 [descriptor demo32, descriptor demo32] (descriptor demo32)
#guard !stableSnapshot 1 1 []
#guard !stableSnapshot (2 ^ 32 - 2) (2 ^ 32 - 2) []
#guard roundUp? demo32 65 64 64 == some 128
#guard roundUp? demo32 65 3 64 == none
#guard roundUp? demo32 65 0 64 == none
#guard roundUp? demo32 65 8192 8192 == none
#guard !ttlAdmitted wall ⟨.monoMs, 7, 1, some 0⟩ 0 1
#guard ttlAdmitted wall ⟨.unixMs, 7, 1, some 0⟩ 0 1
#guard ttlAdmitted wall ⟨.unixMs, 7, 1, some 9⟩ 0 10
#guard ttlAdmitted wall ⟨.unixMs, 7, 1, some 10⟩ 0 10
#guard !ttlAdmitted wall ⟨.unixMs, 7, 1, some 11⟩ 0 10
#guard !ttlAdmitted wall ⟨.unixMs, 7, 1, none⟩ 0 10
#guard draw? .wireStart 5 1 (fromBytes .wireStart 5 1 true [1, 2, 3, 4]) == some 0x01020304
#guard draw? .wireStart 5 1 (fromBytes .wireStart 5 1 true [1, 2, 3]) == none
#guard !mmioDoorbell key key true [(key, .dmb), (key, .doorbell)]
#guard !reclaimable { loan with returned := true }
#guard recover? ⟨1, true, 0⟩ returned (some ⟨1, 42, 0⟩) 2 == none
#guard recover? ⟨1, true, 0⟩ returned (some ⟨1, 43, 0⟩) 2 == some ⟨2, 43, 0⟩

/-- Actual noncoherent transfer and descriptor subregions of a common backing. -/
def transfer : DmaPlan :=
  { target := demo32, data := ⟨15, 31, 1, .tx, 0, 12288, 64, 64, 1, 64⟩
    ring := ⟨15, 32, 1, .tx, 64, 12352, 64, 64, 1, 64⟩
    scope := { key with backing := 15 }, coherent := false }

/-- Call the two public checks directly with exact traces, bypassing plan admission. -/
def directOrder (k ring : OrderScope) : Bool × Bool :=
  (mmioDoorbell k ring false [(k, .clean), (ring, .clean), (k, .dsb), (k, .doorbell)],
   cpuAcquire k ring false [(k, .dsb), (k, .invalidate), (ring, .invalidate), (k, .dsb)])

#guard directOrder transfer.scope transfer.ringScope == (true, true)
#guard directOrder { transfer.scope with first := 1 } transfer.ringScope == (false, false)
#guard directOrder transfer.scope { transfer.ringScope with last := 0 } == (false, false)
#guard directOrder transfer.scope { transfer.ringScope with installation := 2 } == (false, false)
#guard directOrder transfer.scope { transfer.ringScope with attempt := (8, 0, 1, 43) } ==
  (false, false)
#guard directOrder transfer.scope { transfer.ringScope with domain := 4 } == (false, false)

/-- The entire successful device path, including post-interrupt maintenance. -/
theorem complete_path :
    let k := transfer.scope
    dmaStep transfer .cpuExclusive .prepare = some .prepared ∧
    dmaStep transfer .prepared
      (.arm [(k, .clean), (transfer.ringScope, .clean), (k, .dsb), (k, .doorbell)]) =
      some .deviceOwned ∧
    dmaStep transfer .deviceOwned (.complete [(k, .irq)]) = some .completed ∧
    dmaStep transfer .completed
      (.expose [(k, .dsb), (k, .invalidate), (transfer.ringScope, .invalidate), (k, .dsb)]) =
      some .cpuVisible := by decide

/-- Moving the descriptor to line 2 must also move both maintenance operations. -/
def remoteRing : DmaPlan :=
  { transfer with ring := { transfer.ring with offset := 128, base := 12416 } }

/-- Noncoherent handoff with the given descriptor observation. -/
def armRing (ring : OrderScope) : DmaAction :=
  let k := remoteRing.scope
  .arm [(k, .clean), (ring, .clean), (k, .dsb), (k, .doorbell)]

/-- Noncoherent return with the given descriptor observation. -/
def exposeRing (ring : OrderScope) : DmaAction :=
  let k := remoteRing.scope
  .expose [(k, .dsb), (k, .invalidate), (ring, .invalidate), (k, .dsb)]

#guard remoteRing.ready
#guard remoteRing.ringScope == { transfer.scope with first := 2, last := 2 }
#guard dmaStep remoteRing .prepared (armRing remoteRing.ringScope) == some .deviceOwned
#guard dmaStep remoteRing .prepared
  (.arm [(transfer.scope, .clean), (transfer.scope, .dsb), (transfer.scope, .doorbell)]) == none
#guard dmaStep remoteRing .prepared (armRing transfer.ringScope) == none
#guard dmaStep remoteRing .prepared (armRing { remoteRing.ringScope with installation := 0 }) ==
  none
#guard dmaStep remoteRing .completed (exposeRing remoteRing.ringScope) == some .cpuVisible
#guard dmaStep remoteRing .completed (exposeRing transfer.ringScope) == none
#guard dmaStep remoteRing .completed
  (.expose [(transfer.scope, .dsb), (transfer.scope, .invalidate), (transfer.scope, .dsb)]) == none

/-- Absent line geometry blocks even direct calls from later phases. -/
def unmeasured : DmaPlan := { transfer with target := { demo32 with cacheLineBytes := none } }

#guard dmaStep unmeasured .deviceOwned (.complete [(transfer.scope, .irq)]) == none
#guard dmaStep unmeasured .completed (exposeRing unmeasured.ringScope) == none

/-- The device has two independent grants in addition to the snapshot receiver. -/
def snapshotSite : PlatformContract :=
  { mcu with region := fun k =>
      if k = 31 then some transfer.data
      else if k = 32 then some transfer.ring
      else mcu.region k }

/-- The enabled device path and the bounded atomic reader are admitted together. -/
def snapshotReq : Requirements := { req with dma := some transfer, path := .snapshot 1 }

/-- The observer dispatches device trials through the selected plan. -/
def snapshot : EvidenceModel :=
  { model .cortexMR32 demo32 with
    site := snapshotSite, requirements := snapshotReq, observe := trials snapshotReq }

/-- All branches including device trials have concrete witnesses on the snapshot site. -/
theorem snapshot_assumptions : PlatformAssumptions snapshotSite snapshot := by
  have base := model_assumptions _ _ cortex_admitted
  refine ⟨?_, base.observations, base.custody, ?_, base.recovery⟩
  · obtain ⟨profile, _, actual, imageOk, native, region, slots, index, size, clock, _⟩ :=
      base.configuration
    exact ⟨profile, rfl, actual, imageOk, native, region, slots, index, size, clock, rfl⟩
  · refine ⟨rfl, fun _ _ => rfl, base.visibility.2.2.1, ?_⟩
    intro plan enabled
    change some transfer = some plan at enabled
    cases Option.some.inj enabled
    exact ⟨fun _ _ _ => rfl, rfl, rfl⟩

/-- This receiver passes the original installer with both optional branches enabled. -/
theorem snapshot_installs :
    platformInstalled snapshotSite snapshot platform (some .locked) rx0 :=
  ⟨(example_install _ _ cortex_admitted).1, rfl, rfl, rfl, snapshot_assumptions⟩

/-- The installed device accepts preparation and refuses premature access. -/
theorem snapshot_trials :
    snapshot.observe [] (.device .cpuExclusive .prepare) = .device (some .prepared) ∧
    snapshot.observe [] (.device .deviceOwned (.expose [])) = .device none :=
  device_trials snapshot snapshotSite transfer rfl snapshot_assumptions.visibility

#guard admitPlatform snapshotReq snapshotSite == none
#guard admitPlatform { snapshotReq with path := .snapshot 0 } snapshotSite == some .pathExclusion
#guard admitPlatform snapshotReq mcu == some .orderingDma

/-- Reader and DMA data occupy different lines but must also have distinct grant keys. -/
def readerProbe (mapping : Nat) : Option PlatformRefusal :=
  let reader := { rx with backing := 15, mapping, offset := 128 }
  let k := { key with backing := 15, first := 2, last := 2 }
  let r := { snapshotReq with
    mapping := reader, scope := k
    publication := [(k, .cpuRelease), (k, .cpuAcquire)] }
  let p := { snapshotSite with
    region := fun n => if n = 21 then some reader else snapshotSite.region n }
  admitPlatform r p

#guard readerProbe 21 == none
#guard readerProbe 31 == some .capacityPlacement
#guard stableView { rx with backing := 15, mapping := 31, offset := 128 }
  ⟨15, 31, 1, 0, 64, true, 1, 0, 0, 0, false⟩ 0 64

/-- The same layout that fits the last 16 bytes fails a one-past transport check. -/
theorem ice_one_past :
    Transport.Iceoryx2.checkedLayout
      (iceLimits demo32 { metadata := 8, payload := 8, alignment := 8 })
      0xfffffff0 16 ⟨8, 8, 8, 8⟩ = some .extent := by decide

/-- One slot is writable while the independent receiver pin remains stable. -/
theorem independent_grants :
    ReaderMayWrite transfer.data ∧ stableView rx loan 1 64 = true ∧
    lineDisjoint transfer.data rx 64 := by decide

#guard !orderingReady { req with scope := { key with last := 3 } } mcu
#guard transfer.ready
#guard !({ transfer with ring := { transfer.ring with offset := 0 } } : DmaPlan).ready
#guard seedOnce none 1 5 1 (some 0) ⟨5, 1, .safetySeed, some 0⟩ ==
  some (Safety.seedIssuer 1 0 0)

/-- Open on the original descriptor. Return the actual state after one observation. -/
def firstRead (d : ClockDomain) (start : Nat) (c : ClockSource) (n : Option Nat)
    (ready : Bool) : Option (AdmittedWait × Safety.WaitEvent) :=
  (openWait ⟨1, true, true⟩ wall d start 10).map fun w =>
    recheck w c ⟨d, c.source, c.generation, n⟩ ready

/-- Report the held sample and event without assuming a successful admission. -/
def readResult (d : ClockDomain) (start : Nat) (c : ClockSource) (n : Option Nat)
    (ready : Bool) : Option (Option Nat × Safety.WaitEvent) :=
  (firstRead d start c n ready).map fun x => (x.1.loop.clock.held, x.2)

#guard readResult .bootMs 5 wall (some 15) true == some (some 15, .check 15 true)
#guard readResult .monoMs 5 wall (some 4) false == some (some 5, .clockFail)
#guard readResult .unixMs 5 wall (some 4) false == some (some 4, .check 4 false)
#guard readResult .monoMs 7 { wall with maxReading := 32767 } (some 3) false ==
  some (some 7, .clockFail)
#guard readResult .monoMs 59 { wall with maxReading := 65534 } (some 58) true ==
  some (some 59, .clockFail)
#guard readResult .monoMs 100 { wall with generation := 2 } (some 5) true ==
  some (some 100, .clockFail)
#guard readResult .monoMs 100 { wall with generation := 2 } none true ==
  some (some 100, .clockFail)
#guard (openWait ⟨1, true, true⟩ { wall with generation := 2 } .monoMs 5 10).map
  (fun w => (w.admitted.generation, w.loop.clock.held, w.loop.deadline)) == some (2, some 5, 15)
#guard readResult .monoMs 7 wall (some 8) true == some (some 8, .check 8 true)

/-- Tick 8 is forward and marked ready after a successful first check at 7. -/
def nextRead (c : ClockSource) : Option (Option Nat × Safety.WaitStage × Safety.WaitEvent) :=
  (firstRead .monoMs 5 wall (some 7) false).map fun x =>
    let out := recheck x.1 c ⟨.monoMs, 7, c.generation, some 8⟩ true
    (out.1.loop.clock.held, out.1.loop.stage, out.2)

#guard (openWait ⟨1, true, true⟩ { wall with maxReading := 8 } .monoMs 5 10).isNone
#guard (openWait ⟨1, true, true⟩ { wall with scale := ⟨1000000, 9⟩ } .monoMs 5 10).isNone
#guard readResult .monoMs 5 { wall with maxReading := 8 } (some 8) true ==
  some (some 5, .clockFail)
#guard nextRead wall == some (some 8, .done .ready, .wake 8 true)
#guard nextRead { wall with maxReading := 8 } == some (some 7, .done .expired, .clockFail)
#guard nextRead { wall with scale := ⟨1000000, 9⟩ } == some (some 7, .done .expired, .clockFail)
#guard nextRead { wall with generation := 2 } == some (some 7, .done .expired, .clockFail)
#guard sample? .unixMs wall ⟨.unixMs, 7, 0, some 0⟩ == none
#guard issueBasic [⟨5, 0, 0⟩] 1 (some 4) 5 1 ⟨5, 1, .basicsV7, some 3⟩ == none
#guard (issueRuntime (Safety.seedIssuer 1 0 5) (some 4)).1.lastGoodTime == 4
#guard (issueRuntime (Safety.seedIssuer 1 0 5) none).1.lastGoodTime == 5
#guard RevokeFence.enter ⟨1, false, 2 ^ 32 - 1⟩ 1 == none
#guard (judge ⟨8, 0, 1, 42⟩ 0 0 (.delivered [])).exposure == .committed

/-- A wrong-endian descriptor is refused even when the registry itself agrees with it. -/
theorem foreign_descriptor :
    admitPlatform { req with descriptor := descriptor powerPC, registry := [descriptor powerPC] }
      mcu = some .targetAbi := by decide

/-- Match the six concrete deployment fixtures to the actual, unchanged installer. -/
theorem every_family_installs :
    ∀ id : ProfileId,
      ∃ t, platformInstalled (site id t) (model id t) platform (some .locked) rx0 := by
  intro id
  cases id with
  | cortexMR32 => exact ⟨demo32, example_install _ _ cortex_admitted⟩
  | tricoreAurix => exact ⟨aurix, example_install _ _ aurix_admitted⟩
  | aarch64RtosQnx => exact ⟨qnx, example_install _ _ qnx_admitted⟩
  | linuxPosix64 => exact ⟨linux, example_install _ _ linux_admitted⟩
  | bigEndian => exact ⟨powerPC, example_install _ _ big_admitted.1⟩

/-- The additional 64-bit big-endian variant also installs. -/
theorem s390x_installs :
    platformInstalled (site .bigEndian s390x) (model .bigEndian s390x) platform (some .locked)
      rx0 :=
  example_install _ _ big_admitted.2

private def observed : InstallEvidence :=
  ⟨[.wireStart], [⟨5,1,.wireStart,some 7⟩], true, false, 0, none⟩

#guard admitObserved req mcu observed == none
#guard admitObserved req mcu { observed with samples := [] } == some .sources
#guard admitObserved { req with draws := [] } mcu observed == some .sources
#guard admitObserved req mcu { observed with needs64 := true } == some .pathExclusion
#guard let good := { observed with secondary := 1, window := some (2,2,[(2,2)]) }
       admitObserved snapshotReq snapshotSite good == none &&
         admitObserved snapshotReq snapshotSite observed == some .pathExclusion &&
         admitObserved snapshotReq snapshotSite { good with window := some (2,2,[(2,4)]) } ==
           some .pathExclusion

end UPProtocol.Platform.Examples

/-! ## Relocated ground tests from `UPProtocol.Thm.Platform.Memory` -/

namespace UPProtocol

namespace Platform

#guard !stableSnapshot 0 0 []

#guard !stableSnapshot 2 4 []

#guard !stableSnapshot 2 2 [(2, 4)]

#guard stableSnapshot 2 2 [(2, 2)]

end Platform

end UPProtocol
