import UPProtocol.Spec.Wires.Native
import UPProtocol.Thm.Wires.Rpc

/-!
# Checked native layout and closed wire shapes

## Main definitions
setup validates the released layout. assess gates storage, selection, identity and protection.

## Main theorems
span_correspondence and selected_value connect meaningful bytes to protected shapes.
`extent_select_agrees` ties the single admitted-extent comparison to the selector;
`precopy_value_writer_refused` and `precopy_header_no_identity` place the definite-Value
identity rule before any copy and keep it off header-only frames.
`preflight_header_only_unaligned_admitted`, `preflight_value_unaligned_refused`,
`storage_ok_alignment_free` and `permitted_copy_aligned` check the header-only versus Value
alignment boundary of `req~wire-native-agreement~3`, with `#guard`s for its three examples.

## up-spec References
* up-l1/wires/native/layout-and-abi.adoc
  (req~wire-native-unestablished-frame-refused~1, req~wire-native-unestablished-frame-counted~1)
* up-l1/wires/native/frame-return-and-examples.adoc
  (req~wire-native-receive-view~1, req~wire-native-unpreparable-not-admitted~2)
* up-l1/wires/native/in-place-and-bounds.adoc (req~wire-native-copy-route-control-acquired~2)
* up-l1/wires/native/bounded-execution-and-deadlines.adoc
  (req~wire-native-clock-failure-fail-closed~1)
* up-l1/wires/e2e-profile-v1/native-profile-v1.adoc (req~wire-e2e-native-extent-limit~1)
* up-l1/wires/native/layout-and-abi.adoc (req~wire-native-agreement~3)
* up-l1/wires/e2e-profile-v1/native-profile-v1.adoc (req~wire-e2e-native-span-exact~1)
* up-l1/wires/native/in-place-and-bounds.adoc
  (req~wire-native-copy-route-identity-validation-before-exposure~3)
* up-l1/wires/e2e-profile-v1/common-header-and-crc.adoc (req~wire-e2e-common-refusal-by-name~1)
-/

namespace UPProtocol.Wires.Native

open E2E

/-- At H alone even a contradictory Value pair reaches the header-only wire checks. -/
theorem selected_header (e : Nat) (bs : Bytes) (p : bs.length = 48) (h : e ≠ 48) :
    selectResponse e bs = some .headerOnly := by simp [selectResponse,p,h]

/-- At E alone even a Failed pair requires Value writer preflight. -/
theorem selected_value (e : Nat) (bs : Bytes) (p : bs.length = e) (h : e ≠ 48) :
    selectResponse e bs = some .value := by simp [selectResponse,p,h]

/-- On a tie only the success pair can choose Value. -/
theorem tie_value (bs : Bytes) (p : bs.length = 48) :
    selectResponse 48 bs = some .value ↔ field bs 29 1 = 0 ∧ field bs 30 2 = 0 := by
  simp [selectResponse,p]

/-- The Stage-5 effective ceiling is exactly 8192 bytes. -/
theorem NativeProfile.v1_ceiling : NativeProfile.v1.ceiling = 8192 := by decide

/-- Zero regression to Stage-5: `setup` is, by definition, `setupFor` at `NativeProfile.v1`. -/
theorem setupFor_v1_eq_setup (a : Agreement) (h : Nat) :
    setupFor NativeProfile.v1 a h = setup a h := rfl

/-- Zero regression to Stage-5: `complete` is, by definition, `completeFor` at `v1`. -/
theorem completeFor_v1_eq_complete (a : Agreement) (r : Release) (fs : List Leaf) :
    completeFor NativeProfile.v1 a r fs = complete a r fs := rfl

/-- No profile ceiling exceeds the 32-bit wire `Length` field. -/
theorem NativeProfile.ceiling_le_wire (p : NativeProfile) : p.ceiling ≤ wireU32Max :=
  Nat.min_le_right _ _

/-- No profile ceiling exceeds the profile's own cap. -/
theorem NativeProfile.ceiling_le_cap (p : NativeProfile) :
    p.ceiling ≤ p.maxProtectedExtent :=
  Nat.min_le_left _ _

/-- A profile cap above the 32-bit wire field is clamped to `wireU32Max`. -/
theorem NativeProfile.ceiling_clamped (p : NativeProfile)
    (big : p.maxProtectedExtent > wireU32Max) : p.ceiling = wireU32Max :=
  Nat.min_eq_right (Nat.le_of_lt big)

/-- A profile whose cap exceeds `wireU32Max` sets up exactly like the same-named profile capped at
`wireU32Max`: the clamp, not the caller's number, decides every extent refusal. -/
theorem setupFor_clamps_above_u32_max (p : NativeProfile)
    (big : p.maxProtectedExtent > wireU32Max) (a : Agreement) (h : Nat) :
    setupFor p a h = setupFor ⟨p.name, wireU32Max⟩ a h := by
  have same : p.ceiling = NativeProfile.ceiling ⟨p.name, wireU32Max⟩ := by
    rw [NativeProfile.ceiling_clamped p big]
    simp [NativeProfile.ceiling]
  unfold setupFor completeFor
  rw [same]

/-- Every accepted protected route fits both the selected profile cap and the 32-bit wire
`Length` field, for an arbitrary caller profile. -/
theorem setupFor_extent_bounded (p : NativeProfile) (a : Agreement) (h : Nat) (prot : h ≠ 0)
    (ok : setupFor p a h = none) :
    extent a h ≤ p.maxProtectedExtent ∧ extent a h ≤ wireU32Max := by
  unfold setupFor at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  split at ok
  · contradiction
  split at ok
  · contradiction
  rename_i fits
  have le : extent a h ≤ p.ceiling := Nat.le_of_not_lt fun lt => fits ⟨prot, lt⟩
  exact ⟨Nat.le_trans le p.ceiling_le_cap, Nat.le_trans le p.ceiling_le_wire⟩

/-- Generic form of the extent refusal: above the profile ceiling, setup names `.extent`. -/
theorem setupFor_extent_refused (p : NativeProfile) (a : Agreement) (h : Nat)
    (family : h = 32 ∨ h = 48) (layout : a.expected = a.built)
    (align : a.expected.alignment ≠ 0) (registry : a.deployment.valid = true)
    (encoding : a.deployment.native = some a.encoding) (large : p.ceiling < extent a h) :
    setupFor p a h = some ⟨a.route, a.expected.typeID, .extent⟩ := by
  rcases family with rfl | rfl <;>
    simp [setupFor, supportedHeader, ← layout, align, registry, encoding, large]

/-- Unsupported geometry is rejected before checking layouts or constructing byte lists. -/
theorem setup_header_refused (a : Agreement) (h : Nat) (bad : supportedHeader h = false) :
    setup a h = some ⟨a.route, a.expected.typeID, .header⟩ := by
  simp [setup, setupFor, bad]

/-- Fixed path constraints, header family and alignment hold on every accepted route. -/
theorem setup_boundaries (a : Agreement) (h : Nat) (ok : setup a h = none) :
    (h = 0 ∨ h = 32 ∨ h = 48) ∧ a.expected.alignment ≠ 0 ∧ eligiblePath a h = true := by
  unfold setup setupFor at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  split at ok
  · contradiction
  split at ok
  · contradiction
  split at ok
  · contradiction
  simp_all [supportedHeader]
  grind

/-- A copy receiver can hold every possible Value, including on header-only response routes. -/
theorem setup_copy_capacity (a : Agreement) (h d cap : Nat) (priv safe : Bool)
    (path : a.path = .copy d cap priv safe) (ok : setup a h = none) :
    priv = true ∧ safe = true ∧ (∀ p ∈ a.copyService, p.1 = p.2) ∧
      d ≠ 0 ∧ d % a.expected.alignment = 0 ∧ extent a h ≤ cap := by
  have eligible := (setup_boundaries a h ok).2.2
  simp [eligiblePath, path, Option.all] at eligible
  cases hp : a.copyService <;> simp_all

/-- Arbitrary-precision geometry checks the Value maximum, even for a bodyless reply. -/
theorem protected_extent_refused (a : Agreement) (h : Nat) (family : h = 32 ∨ h = 48)
    (layout : a.expected = a.built) (align : a.expected.alignment ≠ 0)
    (registry : a.deployment.valid = true) (encoding : a.deployment.native = some a.encoding)
    (large : 8192 < extent a h) :
    setup a h = some ⟨a.route, a.expected.typeID, .extent⟩ := by
  exact setupFor_extent_refused _ a h family layout align registry encoding
    (NativeProfile.v1_ceiling ▸ large)

/-- Setup proves exact alignment of the released CRC positions with checked field positions. -/
theorem span_correspondence (a : Agreement) (h : Nat) (protectedRoute : h ≠ 0)
    (ok : setup a h = none) :
    ∃ r fs, a.release = some r ∧ flatten [] 0 a.expected.size a.expected.layout = some fs ∧
      a.built = r.identity ∧ r.encoding = a.encoding ∧ r.spans.flatMap positions = readable fs ∧
      r.profile = "e2e-native-v1" ∧ extent a h ≤ 8192 := by
  unfold setup setupFor at ok
  rw [NativeProfile.v1_ceiling] at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  split at ok
  · contradiction
  split at ok
  · contradiction
  split at ok
  · contradiction
  split at ok
  · contradiction
  split at ok
  · contradiction
  rename_i fs hf
  split at ok
  · contradiction
  rename_i r hr
  split at ok
  · rename_i good
    simp [completeFor, NativeProfile.v1] at good
    refine ⟨r,fs,hr,hf,?_⟩
    grind
  · contradiction

/-- Writer agreement never substitutes hash equality for ABI, layout or generation. -/
theorem writer_identity (a : Agreement) (w : Writer) (ok : matchesWriter a w = true) :
    w.identity = a.expected ∧ w.generation = a.peerGeneration :=
  of_decide_eq_true ((Bool.and_eq_true _ _).mp ok).1

/-- Project one physical span out of the acquired storage. -/
def slice (a : Agreement) (h : Nat) (bs : Bytes) (s : Span) : Bytes :=
  (bs.drop (offset a h + s.offset)).take s.size

/-- Equal field slices yield identical concatenations in declaration order. -/
theorem span_map_congr {xs : List Span} {f g : Span → Bytes} (same : ∀ t ∈ xs, f t = g t) :
    xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.flatMap_cons, same x (by simp),
      ih (fun t ht => same t (by simp [ht]))]

/-- Any changes outside all released slices preserve native coverage, including alignment gaps. -/
theorem excluded_unchanged (a : Agreement) (r : Release) (h : Nat) (x y : Bytes)
    (record : a.release = some r) (same : ∀ s ∈ r.spans, slice a h x s = slice a h y s) :
    meaningful a h x = meaningful a h y := by
  simp only [meaningful,record,Option.map_some,Option.getD_some]
  apply span_map_congr
  exact same

/-- A single physical field-byte change inside one span changes the protected CRC. -/
theorem covered_changed (a : Agreement) (r : Release) (h : Nat) (x y front : Bytes)
    (record : a.release = some r) (left right : List Span) (s : Span)
    (whereAt : r.spans = left ++ s :: right)
    (same : ∀ t ∈ left ++ right, slice a h x t = slice a h y t)
    (pre post : Bytes) (b c : Octet) (diff : b ≠ c)
    (old : slice a h x s = pre ++ b :: post) (new : slice a h y s = pre ++ c :: post) :
    crc (front ++ meaningful a h x) ≠ crc (front ++ meaningful a h y) := by
  have l : left.flatMap (slice a h x) = left.flatMap (slice a h y) :=
    span_map_congr fun t ht => same t (by simp [ht])
  have u : right.flatMap (slice a h x) = right.flatMap (slice a h y) :=
    span_map_congr fun t ht => same t (by simp [ht])
  have stream (bs : Bytes) : meaningful a h bs = r.spans.flatMap (slice a h bs) := by
    simp [meaningful,record]
    rfl
  rw [stream,stream,whereAt,List.flatMap_append,List.flatMap_append,
    List.flatMap_cons,List.flatMap_cons,l,u,old,new]
  simpa only [List.append_assoc,List.cons_append] using single_byte_detected
    (front ++ left.flatMap (slice a h y) ++ pre) (post ++ right.flatMap (slice a h y)) diff

private def geometry (n align : Nat) (spans : List Span) : Agreement :=
  let second := if n = 8 then Layout.field "word" 4 4 4 (.scalar .u32 1 4)
    else Layout.field "word" 8 8 8 (.scalar .u64 1 8)
  let layout := Layout.pair (.field "flag" 0 1 1 (.scalar .u8 1 1)) second
  let i := Identity.mk "Padded" n align layout "le64" true
  ⟨"RPC",i,i,0xf0e2,some ⟨i,0xf0e2,spans,"e2e-native-v1"⟩,1,⟨some 0xf0e2,[]⟩,
    .direct ⟨some 2,2,true,2⟩,none,none⟩

/-- Both layouts pass setup. Prose has 56 physical and 45 CRC bytes, vectors 128 and 49. -/
theorem profile_geometries :
    let prose := geometry 8 4 [⟨0,1⟩,⟨4,4⟩]
    let pair := geometry 64 64 [⟨0,1⟩,⟨8,8⟩]
    setup prose 48 = none ∧ setup pair 48 = none ∧
    extent prose 48 = 56 ∧ 40 + (meaningful prose 48 (List.replicate 56 0)).length = 45 ∧
    extent pair 48 = 128 ∧ 40 + (meaningful pair 48 (List.replicate 128 0)).length = 49 := by
  refine ⟨?_,?_,by decide⟩
  all_goals
    simp (disch := decide) [setup,setupFor,geometry,extent,offset,flatten,guard,completeFor,
      NativeProfile.v1,width,
      readable, List.mergeSort_of_pairwise, ite_eq_left, supportedHeader, eligiblePath,
      Trust.eligible] <;> decide

/-- Both replies pass integrity when only a byte in the alignment gap changes. -/
theorem excluded_gap_control :
    let a := geometry 64 64 [⟨0,1⟩,⟨8,8⟩]
    let bs := writeBE 28 0xd3bf92a1000000800001020304050102030405060708090a7bf89893 ++
      writeBE 20 0x030000000000000000000000aa31bec9a2aedfe4 ++ List.replicate 16 0 ++
      [0x11] ++ List.replicate 7 0 ++ writeBE 8 0x0807060504030201 ++ List.replicate 48 0
    let changed := bs.set 51 1
    setup a 48 = none ∧ bs ≠ changed ∧
      bs.take 40 ++ meaningful a 48 bs = changed.take 40 ++ meaningful a 48 changed ∧
      integrity .response bs (meaningful a 48 bs) true = true ∧
      integrity .response changed (meaningful a 48 changed) true = true := by
  exact ⟨profile_geometries.2.1, by decide +kernel⟩

/-- A sparse two-field Value of `size` bytes at `align`, released under profile name `name`. -/
private def sparseFrame (size align : Nat) (name : String) : Agreement :=
  let layout := Layout.pair (.field "flag" 0 1 1 (.scalar .u8 1 1))
    (.field "samples" 8 8 1 (.scalar .u8 8 8))
  let i := Identity.mk "Frame" size align layout "le64" true
  ⟨"Camera",i,i,0xf0e2,some ⟨i,0xf0e2,[⟨0,1⟩,⟨8,8⟩],name⟩,1,⟨some 0xf0e2,[]⟩,
    .direct ⟨some 2,2,true,2⟩,none,none⟩

/-- Illustrative 64 KiB automotive camera/lidar profile (not a Stage-5 profile). -/
private def camera64k : NativeProfile := ⟨"e2e-native-camera-64k", 65536⟩

/-- Illustrative caller profile whose cap (2^40) exceeds the 32-bit wire field. -/
private def huge40 : NativeProfile := ⟨"e2e-native-huge", 2^40⟩

/-- Custom-profile witness. A 65536-byte protected extent is accepted under a 64 KiB profile and
refused by Stage-5 `setup`. The release must name the selected profile: a `v1` release is refused
under the 64 KiB profile. On a `2^40` profile the clamp still accepts `E = wireU32Max` and refuses
`E = wireU32Max + 1`. -/
theorem setupFor_custom_profile_witness :
    extent (sparseFrame 65472 64 camera64k.name) 48 = 65536 ∧
    setupFor camera64k (sparseFrame 65472 64 camera64k.name) 48 = none ∧
    setup (sparseFrame 65472 64 camera64k.name) 48 = some ⟨"Camera", "Frame", .extent⟩ ∧
    setup (sparseFrame 65472 64 "e2e-native-v1") 48 = some ⟨"Camera", "Frame", .extent⟩ ∧
    setupFor camera64k (sparseFrame 65472 64 "e2e-native-v1") 48 =
      some ⟨"Camera", "Frame", .spans⟩ ∧
    extent (sparseFrame (wireU32Max - 48) 1 huge40.name) 48 = wireU32Max ∧
    setupFor huge40 (sparseFrame (wireU32Max - 48) 1 huge40.name) 48 = none ∧
    extent (sparseFrame (wireU32Max - 47) 1 huge40.name) 48 = wireU32Max + 1 ∧
    setupFor huge40 (sparseFrame (wireU32Max - 47) 1 huge40.name) 48 =
      some ⟨"Camera", "Frame", .extent⟩ := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, by decide, ?_, by decide, ?_⟩
  · simp (disch := decide) [setupFor, sparseFrame, camera64k, extent, offset, flatten, guard,
      completeFor, width, readable, List.mergeSort_of_pairwise, ite_eq_left, supportedHeader,
      eligiblePath, Trust.eligible, NativeProfile.ceiling, wireU32Max] <;> decide
  · exact setupFor_extent_refused _ _ 48 (by decide) rfl (by decide) (by decide) rfl (by decide)
  · exact setupFor_extent_refused _ _ 48 (by decide) rfl (by decide) (by decide) rfl (by decide)
  · simp (disch := decide) [setupFor, sparseFrame, camera64k, extent, offset, flatten, guard,
      completeFor, width, readable, List.mergeSort_of_pairwise, ite_eq_left, supportedHeader,
      eligiblePath, Trust.eligible, NativeProfile.ceiling, wireU32Max] <;> decide
  · simp (disch := decide) [setupFor, sparseFrame, huge40, extent, offset, flatten, guard,
      completeFor, width, readable, List.mergeSort_of_pairwise, ite_eq_left, supportedHeader,
      eligiblePath, Trust.eligible, NativeProfile.ceiling, wireU32Max] <;> decide
  · exact setupFor_extent_refused _ _ 48 (by decide) rfl (by decide) (by decide) rfl (by decide)

/-- Membership failure does not evaluate time, identifiers or native admission. -/
theorem screened_missing (m : Mode) (a : Agreement) (f : Frame) (p : Plan)
    (time : Unit → Bool) (late : Unit → Refusal) (missing : member p f.packet.sender = false) :
    screened m a f p time late =
      {reject .membership with
        gates := [.membership], charge := some (Rpc.debit p.key .membership)} :=
  by
    unfold screened
    dsimp only
    split <;> simp_all [Rpc.screen, Rpc.Screen.trace, callCause, reject, Rpc.Failure.chargesFrame]
    rename_i he
    have h := (Rpc.screen_eq_checked ..).mp he
    simp [missing] at h

/-- A member failing its time check can only charge a frame for a chargeable cause. -/
theorem screened_expired (m : Mode) (a : Agreement) (f : Frame) (p : Plan)
    (time : Unit → Bool) (late : Unit → Refusal)
    (known : member p f.packet.sender = true) (expired : time () = false) :
    screened m a f p time late =
      {reject (late ()) with
        gates := [.membership,.time],
        charge := if (callCause (late ())).chargesFrame then
          some (Rpc.debit p.key (callCause (late ()))) else none} := by
  unfold screened
  dsimp only
  split <;> simp_all [Rpc.screen, Rpc.Screen.trace, reject]
  rename_i he
  have h := (Rpc.screen_eq_checked ..).mp he
  simp [expired] at h

/-- A failed wall read closes the correlated call, with no frame debit. -/
theorem timed_reply_clock_failure_uncharged (c : Rpc.Client) (t : Rpc.Tenure)
    (a : Agreement) (f : Frame) (op : Unit → Bool) (created ttl : Option Nat)
    (token : Rpc.Claim c) (tie : Rpc.correlate c t = some token)
    (known : member c.plan f.packet.sender = true) :
    let r := timedReply c t a f none op created ttl
    r.charge = none ∧ r.outcome = .error .clock ∧
      r.client = some ⟨{c with claimed := false, openCall := false},
        some (Rpc.timeoutName {c with claimed := false})⟩ := by
  have hopen : c.openCall = true := by
    unfold Rpc.correlate at tie
    split at tie
    · rename_i h; exact h.2.2.2.1
    · cases tie
  simp [timedReply, tie, screened_expired, known, Rpc.timeVerdict, lateRefusal, reject,
    callCause, Rpc.stepDueFirst, Rpc.step, hopen]

/-- A readable clock past the deadline instead posts exactly one deadline debit. -/
theorem timed_reply_ttl_charged (c : Rpc.Client) (t : Rpc.Tenure) (a : Agreement)
    (f : Frame) (now : Nat) (op : Unit → Bool) (created ttl : Option Nat)
    (token : Rpc.Claim c) (tie : Rpc.correlate c t = some token)
    (known : member c.plan f.packet.sender = true)
    (late : isWithinDeadline now c.deadline = false) :
    (timedReply c t a f (some now) op created ttl).charge =
      some (Rpc.debit c.plan.key .ttl) := by
  simp [timedReply, tie, screened_expired, known, Rpc.timeVerdict, late, lateRefusal,
    reject, callCause, Rpc.Failure.chargesFrame]

/-- Failed native correlation cannot charge the current call or run membership. -/
theorem bad_tie_unchanged (c : Rpc.Client) (t : Rpc.Tenure) (a : Agreement) (f : Frame)
    (now : Nat) (bad : t ≠ c.tenure) :
    receiveReply c t a f now = {reject .tie with client := some {call := c}} := by
  simp [receiveReply,timedReply,Rpc.correlate,bad]

/-- Neither a clock failure nor a storage fault may mask an absent raw member. -/
theorem reply_membership_first (c : Rpc.Client) (t : Rpc.Tenure) (a : Agreement) (f : Frame)
    (now : Option Nat) (op : Unit → Bool) (token : Rpc.Claim c)
    (ok : Rpc.correlate c t = some token) (missing : member c.plan f.packet.sender = false)
    (timely : now.any (fun t => t ≤ c.deadline) = true) :
    let r := timedReply c t a f now op
    r.gates = [.membership] ∧ r.charge = some (Rpc.debit c.plan.key .membership) ∧
      r.client = some {call := Rpc.refuse token .membership} := by
  cases now with
  | none => simp at timely
  | some n =>
    simp only [Option.any_some, decide_eq_true_eq] at timely
    have hnotGt : ¬ c.deadline < n := by omega
    simp [timedReply, ok, screened_missing, missing, reject, callCause, Rpc.stepDueFirst,
      Rpc.step, hnotGt, timely]

/-- The call's own wall deadline is necessary regardless of any other supplied bound. -/
theorem late_no_result (c : Rpc.Client) (t : Rpc.Tenure) (a : Agreement) (f : Frame)
    (now : Nat) (op : Unit → Bool) (late : c.deadline < now) :
    (timedReply c t a f (some now) op).outcome.toOption = none := by
  unfold timedReply
  split
  · rfl
  have v : Rpc.timeVerdict c.deadline ⟨some now, none, none, op ()⟩ = .callExpired := by
    simp [Rpc.timeVerdict, isWithinDeadline, Nat.not_le.mpr late]
  cases h : member c.plan f.packet.sender <;>
    simp [screened_missing, screened_expired, v, h, reject, Except.toOption]

/-- On a tied arrival, release the claim even on a refusal with deferred return. -/
theorem tied_releases (c : Rpc.Client) (t : Rpc.Tenure) (a : Agreement) (f : Frame)
    (now : Nat) (token : Rpc.Claim c) (ok : Rpc.correlate c t = some token) :
    ((receiveReply c t a f now).client.map (·.call.claimed)) = some false := by
  rw [receiveReply, timedReply, ok]
  dsimp only
  rw [← Rpc.commitHeldDueFirst_eq_stepDueFirst]
  exact congrArg some (Rpc.commitHeldDueFirst_arrival_releases _ _ _)

/-- The CRC input length is the sum of in-bounds released span lengths. -/
theorem coverage_length (a : Agreement) (h : Nat) (bs : Bytes) (r : Release)
    (record : a.release = some r)
    (fits : ∀ s ∈ r.spans, offset a h + s.offset + s.size ≤ bs.length) :
    (meaningful a h bs).length = (r.spans.map Span.size).sum := by
  simp only [meaningful,record,Option.map_some,Option.getD_some,List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro s hs
  apply List.length_take_of_le
  rw [List.length_drop]
  have := fits s hs
  omega

/-- Admitted storage always has a non-null address, including for a present
zero-byte value. -/
theorem storage_non_null (a : Agreement) (f : Frame) (ok : storageOK a f) : f.base ≠ 0 := by
  simp [storageOK] at ok
  exact ok.2.1

/-- `req~wire-native-agreement~3`: legal outer-extent access checks no alignment, so it is the
same for every agreed alignment. -/
theorem storage_ok_alignment_free (a b : Agreement) (f : Frame) : storageOK a f = storageOK b f :=
  rfl

/-- A copy route's own storage is `A`-aligned whenever the copy path is permitted: the
header-only branch's only alignment check on a copy route. -/
theorem permitted_copy_aligned (a : Agreement) (f : Frame) (dest cap : Nat) (res st : Bool)
    (ok : permitted (.copy dest cap res st) a f = true) : dest % a.expected.alignment = 0 := by
  simp [permitted] at ok
  exact ok.2.2.2.1

/-- The carried classification selects exactly the neutral selector's branch on the judged
bytes, so consuming it never re-compares the extent. -/
theorem extent_select_agrees (m : Mode) (a : Agreement) (bs : Bytes) (x : AdmittedExtent)
    (h : admittedExtent m a bs.length = some x) : select m a bs = some (x.branch bs) := by
  cases m with
  | plain =>
    simp only [admittedExtent] at h
    split at h
    · cases h; simp_all [select, AdmittedExtent.branch]
    · cases h
  | ingress t =>
    simp only [admittedExtent] at h
    split at h
    · cases h; simp_all [select, AdmittedExtent.branch]
    · cases h
  | reply c tie =>
    simp only [admittedExtent, header] at h
    simp only [select, header, selectResponse]
    by_cases hE : bs.length = extent a 48
    · by_cases h48 : extent a 48 = 48
      · simp only [hE, h48, ↓reduceIte, Option.some.injEq] at h
        subst h
        have hl : bs.length = 48 := hE.trans h48
        by_cases hp : field bs 29 1 = 0 ∧ field bs 30 2 = 0 <;>
          simp [hl, h48, hp, AdmittedExtent.branch]
      · simp only [hE, h48, ↓reduceIte, Option.some.injEq] at h
        subst h
        have hl : bs.length ≠ 48 := by omega
        simp [hE, h48, AdmittedExtent.branch]
    · by_cases hl : bs.length = 48
      · have hne : extent a 48 ≠ 48 := by omega
        have hne' : ¬ (48 = extent a 48) := by omega
        simp only [hl, hne', ↓reduceIte, Option.some.injEq] at h
        subst h
        simp [hl, hne, AdmittedExtent.branch]
      · simp [hE, hl] at h

/-- A passed pre-copy admission had legal storage and an eligible access path. -/
theorem precopy_ok_access (m : Mode) (a : Agreement) (f : Frame) (x : AdmittedExtent)
    (h : precopy m a f = .ok x) : storageOK a f = true ∧ permitted a.path a f = true := by
  unfold precopy at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals simp_all

/-- A plain arrival cannot pass without the agreed identifier. -/
theorem plain_precopy_encoding (a : Agreement) (f : Frame) (x : AdmittedExtent)
    (ok : precopy .plain a f = .ok x) :
    f.packet.present = true ∧ f.packet.encoding = a.encoding := by
  have present := (precopy_ok_access .plain a f x ok).1
  simp [storageOK] at present
  refine ⟨present.1, ?_⟩
  apply Classical.byContradiction
  intro bad
  cases h : setup a 0 <;>
    simp [precopy, header, h, present.1, bad, bind, Except.bind, throw, throwThe,
      MonadExceptOf.throw] at ok

/-- `req~wire-native-copy-route-identity-validation-before-exposure~3`: on a definite Value
(`P = E`, not the equal-extent response), the writer identity is refused by the pre-copy
admission itself, before any post-admission payload copy. -/
theorem precopy_value_writer_refused (m : Mode) (a : Agreement) (f : Frame)
    (hSetup : setup a (header m) = none)
    (hExit : header m = 0 → f.packet.present = true ∧ f.packet.encoding = a.encoding)
    (hStore : storageOK a f = true) (hPerm : permitted a.path a f = true)
    (hX : admittedExtent m a f.packet.bytes.length = some .value)
    (hW : f.writer.any (matchesWriter a) = false) :
    precopy m a f = .error .writer := by
  by_cases h0 : header m = 0
  · obtain ⟨hp, he⟩ := hExit h0
    rw [h0] at hSetup
    simp [precopy, valueIdentity, h0, hSetup, hp, he, hStore, hPerm, hX, hW]
    rfl
  · simp [precopy, valueIdentity, h0, hSetup, hStore, hPerm, hX, hW]
    rfl

/-- A provisional header-only response passes the pre-copy admission without any writer layout or
ABI comparison and without any outer-address check, whatever its writer evidence
(`req~wire-native-agreement~3`). -/
theorem precopy_header_no_identity (c : Rpc.Client) (tie : Rpc.Tenure) (a : Agreement)
    (f : Frame) (hSetup : setup a 48 = none) (hStore : storageOK a f = true)
    (hPerm : permitted a.path a f = true) (hLen : f.packet.bytes.length = 48)
    (hE : extent a 48 ≠ 48) :
    precopy (.reply c tie) a f = .ok .header := by
  have hne : ¬ (48 = extent a 48) := fun e => hE e.symm
  simp [precopy, header, hSetup, hStore, hPerm, admittedExtent, hLen, hne]
  rfl

/-- `req~wire-native-agreement~3`: a direct header-only response (`P = H = 48`, `E ≠ H`) is
admitted to the E2E wire whatever its outer payload address, for example base `65` with
`A = 2`: no outer-address alignment, inner address, layout or ABI check runs. -/
theorem preflight_header_only_unaligned_admitted (c : Rpc.Client) (tie : Rpc.Tenure)
    (a : Agreement) (f : Frame) (hSetup : setup a 48 = none) (hStore : storageOK a f = true)
    (hPerm : permitted a.path a f = true) (hLen : f.packet.bytes.length = 48)
    (hE : extent a 48 ≠ 48) :
    preflight (.reply c tie) a f = .ok .headerOnly := by
  simp only [preflight, precopy_header_no_identity c tie a f hSetup hStore hPerm hLen hE]
  rfl

/-- `req~wire-native-agreement~3`: on a definite Value, after writer agreement, an outer payload
address of the judged storage that is not `A`-aligned (for example `65` with `A = 2`) is refused
as a native-shape storage failure before any copy, inner pointer or view. -/
theorem preflight_value_unaligned_refused (m : Mode) (a : Agreement) (f : Frame)
    (prot : header m ≠ 0) (hSetup : setup a (header m) = none) (hStore : storageOK a f = true)
    (hPerm : permitted a.path a f = true)
    (hX : admittedExtent m a f.packet.bytes.length = some .value)
    (hW : f.writer.any (matchesWriter a) = true)
    (hMis : (judgedAddress a f + offset a (header m)) % a.expected.alignment ≠ 0) :
    precopy m a f = .error .storage ∧ preflight m a f = .error .storage := by
  have hp : precopy m a f = .error .storage := by
    simp [precopy, valueIdentity, prot, hSetup, hStore, hPerm, hX, hW, hMis]
    rfl
  refine ⟨hp, ?_⟩
  simp only [preflight, hp]
  rfl

/-- A frame of the given length at the given base on the given agreement, with its writer. -/
private def at65 (a : Agreement) (base n : Nat) : Frame :=
  ⟨⟨List.replicate n 0, ⟨"s",1,1,1,1⟩, some 0, a.encoding, true⟩, base, n,
    some ⟨a.expected, a.peerGeneration, none⟩, 1, n, true, .owned⟩

/-- The prose geometry (`A = 4`, `E = 56`) on a direct and on a copy route. -/
private def boundary (p : Path) : Agreement := {geometry 8 4 [⟨0,1⟩,⟨4,4⟩] with path := p}

-- Direct header-only response at base 65: admitted to E2E verification.
#guard match preflight (.reply ⟨⟨1,1,1⟩, ⟨⟨.response,1,none,.explicitNone⟩, [], .unconfigured⟩,
    1, ⟨1,1⟩, 100, true, false, none, none⟩ ⟨1,1,1⟩)
    (boundary (.direct ⟨some 2,2,true,2⟩)) (at65 (boundary (.direct ⟨some 2,2,true,2⟩)) 65 48) with
  | .ok .headerOnly => true
  | _ => false
-- Copy-route header-only response into aligned copy storage 1024: admitted.
#guard match preflight (.reply ⟨⟨1,1,1⟩, ⟨⟨.response,1,none,.explicitNone⟩, [], .unconfigured⟩,
    1, ⟨1,1⟩, 100, true, false, none, none⟩ ⟨1,1,1⟩)
    (boundary (.copy 1024 128 true true)) (at65 (boundary (.copy 1024 128 true true)) 65 48) with
  | .ok .headerOnly => true
  | _ => false
-- Direct Value response at base 65: refused as a native-shape alignment failure.
#guard match preflight (.reply ⟨⟨1,1,1⟩, ⟨⟨.response,1,none,.explicitNone⟩, [], .unconfigured⟩,
    1, ⟨1,1⟩, 100, true, false, none, none⟩ ⟨1,1,1⟩)
    (boundary (.direct ⟨some 2,2,true,2⟩)) (at65 (boundary (.direct ⟨some 2,2,true,2⟩)) 65 56) with
  | .error .storage => true
  | _ => false

private def errOf {α : Type} : Except SendError α → Option SendError
  | .error e => some e
  | .ok _ => none

/-- The prose reply geometry (`A = 4`, `E = 56`), which passes protected setup. -/
private def prose : Agreement := geometry 8 4 [⟨0,1⟩,⟨4,4⟩]
private def value8 : Bytes := List.replicate 8 0

-- The named tuple check precedes body dispatch in the native producer.
#guard errOf (emitReply prose ⟨1, 1, ⟨0, 1⟩, 4, .ok, 0⟩ (some value8)) ==
  some (.fieldOutOfRange .result)
#guard errOf (emitReply prose ⟨1, 1, ⟨0, 1⟩, 1, .ok, 0⟩ none) == some (.fieldOutOfRange .status)
#guard errOf (emitReply prose ⟨1, 1, ⟨0, 1⟩, 2, .aborted, 0⟩ none) ==
  some (.fieldOutOfRange .refusalKind)
#guard errOf (emitReply prose ⟨1, 1, ⟨0, 1⟩, 1, .invalidArgument, 0⟩ (some value8)) ==
  some .response
#guard errOf (emitReply prose ⟨1, 1, ⟨0, 1⟩, 0, .ok, 0⟩ none) == some .response
#guard (emitReply prose ⟨1, 1, ⟨0, 1⟩, 0, .ok, 0⟩ (some value8)).isOk

-- The shared registry check refuses protected native setup when the native
-- identifier is reused as a serialized inner identifier; an unrelated registry is accepted.
#guard setup {prose with deployment := ⟨some 0xf0e2, [(0xf006, ⟨0xf0e2, 3, 2, none, none⟩)]⟩}
  48 == some ⟨"RPC", "Padded", .identifier⟩
#guard setup {prose with deployment := ⟨some 0xf0e2, [(0xf006, ⟨0xf001, 3, 2, none, none⟩)]⟩}
  48 == none

-- A definite 56-byte Value with no writer evidence on a copy route is refused by
-- the pre-copy admission itself; a header-only response with no writer is not.
private def noWriter (a : Agreement) (n : Nat) : Frame := {at65 a 4096 n with writer := none}
private def copyProse : Agreement := boundary (.copy 1024 128 true true)
private def replyMode : Mode := .reply ⟨⟨1,1,1⟩, ⟨⟨.response,1,none,.explicitNone⟩, [],
  .unconfigured⟩, 1, ⟨1,1⟩, 100, true, false, none, none⟩ ⟨1,1,1⟩
#guard match precopy replyMode copyProse (noWriter copyProse 56) with
  | .error .writer => true
  | _ => false
#guard match precopy replyMode copyProse (noWriter copyProse 48) with
  | .ok .header => true
  | _ => false

-- Setup checks use the largest Value on the route, even if a short reply would fit.
private def limitCase (n : Nat) : Agreement :=
  let i : Identity := ⟨"Extent", n, 8, .field "tag" 0 1 1 (.scalar .u8 1 1),
    "abi", true⟩
  { prose with
    expected := i, built := i
    release := some ⟨i,prose.encoding,[⟨0,1⟩],"e2e-native-v1"⟩ }

#guard [32, 48].all fun h =>
  let a := limitCase (8192 - h)
  extent a h == 8192 && (setup a h).isNone
#guard [8193, 8200, 2^64 + 48].all fun n =>
  let a := limitCase (n - 48)
  extent a 48 == n && setup a 48 == some ⟨"RPC", "Extent", .extent⟩
#guard [Path.direct ⟨some 1,2,false,2⟩, .direct ⟨none,2,false,2⟩, .direct ⟨some 3,2,true,1⟩,
    .copy 1024 56 false true, .copy 1024 56 true false, .copy 1024 48 true true,
    .copy 0 56 true true, .copy 1025 56 true true].all fun p =>
  setup (boundary p) 48 == some ⟨"RPC", "Padded", .path⟩
#guard setup {copyProse with copyService := some (2,1)} 48 == some ⟨"RPC", "Padded", .path⟩
#guard setup {copyProse with copyService := some (2,2)} 48 == none
#guard setup (boundary (.copy 1024 56 true true)) 48 == none

/-- Shared control and metadata are both complete before the receiving frame is built. -/
theorem acquire_records_iff (n : Nat) (ctl md : Span) (reserved safe : Bool) :
    (acquireRecords n ctl md reserved safe).isSome = true ↔
      reserved = true ∧ safe = true ∧ ctl.offset + ctl.size ≤ n ∧ md.offset + md.size ≤ n := by
  unfold acquireRecords
  split
  · split <;> simp_all <;> grind
  · simp_all <;> grind

#guard (acquireRecords 32 ⟨0,8⟩ ⟨8,24⟩ true true).isSome
#guard (acquireRecords 31 ⟨0,8⟩ ⟨8,24⟩ true true).isNone
#guard (acquireRecords 7 ⟨0,8⟩ ⟨0,0⟩ true true).isNone
#guard (acquireRecords 32 ⟨0,8⟩ ⟨8,24⟩ true false).isNone

/-! ## Released spans, extent classification and named refusals -/

/-- One-step characterization of the span check: the head starts at or after the cursor, is
nonempty and contained, and the tail starts at least one unreleased octet later. -/
theorem ordered_cons (size next : Nat) (s : Span) (ss : List Span) :
    ordered size next (s :: ss) = true ↔
      (next ≤ s.offset ∧ 0 < s.size ∧ s.offset + s.size ≤ size) ∧
        ordered size (s.offset + s.size + 1) ss = true := by
  simp [ordered]

/-- An empty span is refused wherever it appears first. -/
theorem ordered_empty_span (size next : Nat) (s : Span) (ss : List Span) (h : s.size = 0) :
    ordered size next (s :: ss) = false := by
  simp [ordered, h]

/-- A span starting before the cursor is refused: spans are in increasing order. -/
theorem ordered_out_of_order (size next : Nat) (s : Span) (ss : List Span)
    (h : s.offset < next) : ordered size next (s :: ss) = false := by
  rw [Bool.eq_false_iff]
  intro ok
  have := ((ordered_cons size next s ss).mp ok).1.1
  omega

/-- Containment boundary: a span ending one octet past the type size is refused. -/
theorem ordered_overrun (size next : Nat) (s : Span) (ss : List Span)
    (h : size < s.offset + s.size) : ordered size next (s :: ss) = false := by
  rw [Bool.eq_false_iff]
  intro ok
  have := ((ordered_cons size next s ss).mp ok).1.2.2
  omega

/-- Containment boundary: a single nonempty span ending exactly at the type size is accepted. -/
theorem ordered_exact_end (size next : Nat) (s : Span) (lo : next ≤ s.offset)
    (pos : 0 < s.size) (fit : s.offset + s.size = size) : ordered size next [s] = true := by
  rw [ordered_cons]
  exact ⟨⟨lo, pos, by omega⟩, rfl⟩

/-- Maximal merging: a span beginning exactly where its predecessor ends is refused, so
adjacent released spans must have been merged. -/
theorem ordered_adjacent (size next : Nat) (s t : Span) (ss : List Span)
    (touch : t.offset = s.offset + s.size) : ordered size next (s :: t :: ss) = false := by
  rw [Bool.eq_false_iff]
  intro ok
  have := ((ordered_cons _ _ t ss).mp ((ordered_cons size next s (t :: ss)).mp ok).2).1.1
  omega

/-- Exact two-span rule: both are nonempty and contained, and at least one unreleased octet
separates them. -/
theorem ordered_pair (size next : Nat) (s t : Span) :
    ordered size next [s, t] = true ↔
      (next ≤ s.offset ∧ 0 < s.size ∧ s.offset + s.size ≤ size) ∧
        (s.offset + s.size + 1 ≤ t.offset ∧ 0 < t.size ∧ t.offset + t.size ≤ size) := by
  simp [ordered]

/-- Every span of an accepted list is nonempty, contained and at or after the cursor. -/
theorem ordered_contained (size next : Nat) (ss : List Span)
    (h : ordered size next ss = true) :
    ∀ s ∈ ss, next ≤ s.offset ∧ 0 < s.size ∧ s.offset + s.size ≤ size := by
  induction ss generalizing next with
  | nil => simp
  | cons s rest ih =>
    obtain ⟨hs, tail⟩ := (ordered_cons size next s rest).mp h
    intro x mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact hs
    · have := ih _ tail x mem
      omega

/-- A direct route judges the arrival base. -/
theorem judgedAddress_direct (a : Agreement) (f : Frame) (t : Trust)
    (h : a.path = .direct t) : judgedAddress a f = f.base := by
  simp [judgedAddress, h]

/-- A copy route judges its setup-reserved private destination. -/
theorem judgedAddress_copy (a : Agreement) (f : Frame) (dest cap : Nat) (res st : Bool)
    (h : a.path = .copy dest cap res st) : judgedAddress a f = dest := by
  simp [judgedAddress, h]

/-- On a copy route the judged address never depends on the arrival, so a different arrival
base cannot move the alignment check. -/
theorem judgedAddress_copy_frame_free (a : Agreement) (f g : Frame) (dest cap : Nat)
    (res st : Bool) (h : a.path = .copy dest cap res st) :
    judgedAddress a f = judgedAddress a g := by
  simp [judgedAddress, h]

/-- On a direct route the judged address follows the arrival base exactly. -/
theorem judgedAddress_direct_follows (a : Agreement) (f g : Frame) (t : Trust)
    (h : a.path = .direct t) : judgedAddress a f = judgedAddress a g ↔ f.base = g.base := by
  simp [judgedAddress, h]

/-- A permitted copy route judges a non-null, aligned address distinct from the arrival base. -/
theorem judgedAddress_copy_permitted (a : Agreement) (f : Frame) (dest cap : Nat)
    (res st : Bool) (h : a.path = .copy dest cap res st)
    (ok : permitted a.path a f = true) :
    judgedAddress a f ≠ 0 ∧ judgedAddress a f ≠ f.base ∧
      judgedAddress a f % a.expected.alignment = 0 := by
  rw [judgedAddress_copy a f dest cap res st h]
  simp [permitted, h] at ok
  exact ⟨ok.2.1, ok.2.2.1, ok.2.2.2.1⟩

/-- A response route delegates to the response selector at the route's own extent. -/
theorem select_reply (c : Rpc.Client) (tie : Rpc.Tenure) (a : Agreement) (bs : Bytes) :
    select (.reply c tie) a bs = selectResponse (extent a 48) bs := rfl

/-- An unprotected route admits exactly the extent `E` as a Value. -/
theorem select_plain_value (a : Agreement) (bs : Bytes) (h : bs.length = extent a 0) :
    select .plain a bs = some .value := by
  simp [select, header, h]

/-- An unprotected route refuses every other length, including `E + 1` and `E - 1`. -/
theorem select_plain_refused (a : Agreement) (bs : Bytes) (h : bs.length ≠ extent a 0) :
    select .plain a bs = none := by
  simp [select, header, h]

/-- A protected non-response route admits exactly its extent as a Value. -/
theorem select_ingress_value (t : Replay.Table) (a : Agreement) (bs : Bytes)
    (h : bs.length = extent a (header (.ingress t))) :
    select (.ingress t) a bs = some .value := by
  simp [select, h]

/-- A protected non-response route refuses every other length. -/
theorem select_ingress_refused (t : Replay.Table) (a : Agreement) (bs : Bytes)
    (h : bs.length ≠ extent a (header (.ingress t))) : select (.ingress t) a bs = none := by
  simp [select, h]

/-- Only a response route can select the header-only branch. -/
theorem select_headerOnly_reply (m : Mode) (a : Agreement) (bs : Bytes)
    (h : select m a bs = some .headerOnly) : ∃ c tie, m = .reply c tie := by
  cases m with
  | plain => simp only [select] at h; split at h <;> cases h
  | ingress t => simp only [select] at h; split at h <;> cases h
  | reply c tie => exact ⟨c, tie, rfl⟩

/-- Any selected branch has an admitted length: the route extent or the 48-octet header. -/
theorem select_admitted_length (m : Mode) (a : Agreement) (bs : Bytes) (br : Branch)
    (h : select m a bs = some br) : bs.length = extent a (header m) ∨ bs.length = 48 := by
  cases m with
  | plain => simp only [select] at h; split at h <;> first | exact Or.inl ‹_› | cases h
  | ingress t => simp only [select] at h; split at h <;> first | exact Or.inl ‹_› | cases h
  | reply c tie =>
    simp only [select, selectResponse, header] at h ⊢
    by_cases h48 : bs.length = 48
    · exact Or.inr h48
    · by_cases he : bs.length = extent a 48
      · exact Or.inl he
      · simp [h48, he] at h

/-- Outside a response route the single admitted extent is `E`, classified as a Value. -/
theorem admittedExtent_value (m : Mode) (a : Agreement) (n : Nat)
    (nonreply : ∀ c tie, m ≠ .reply c tie) (h : n = extent a (header m)) :
    admittedExtent m a n = some .value := by
  cases m with
  | plain => simp [admittedExtent, h]
  | ingress t => simp [admittedExtent, h]
  | reply c tie => exact absurd rfl (nonreply c tie)

/-- Outside a response route every other extent is refused, including `E ± 1` and `H`. -/
theorem admittedExtent_refused (m : Mode) (a : Agreement) (n : Nat)
    (nonreply : ∀ c tie, m ≠ .reply c tie) (h : n ≠ extent a (header m)) :
    admittedExtent m a n = none := by
  cases m with
  | plain => simp [admittedExtent, h]
  | ingress t => simp [admittedExtent, h]
  | reply c tie => exact absurd rfl (nonreply c tie)

/-- Response tie: `P = E = H = 48` is classified `tie`, leaving the branch to the header pair. -/
theorem admittedExtent_reply_tie (c : Rpc.Client) (tie : Rpc.Tenure) (a : Agreement)
    (h : extent a 48 = 48) : admittedExtent (.reply c tie) a 48 = some .tie := by
  simp [admittedExtent, header, h]

/-- Response Value: `P = E` with `E ≠ H` is a definite Value. -/
theorem admittedExtent_reply_value (c : Rpc.Client) (tie : Rpc.Tenure) (a : Agreement)
    (n : Nat) (h : n = extent a 48) (ne : extent a 48 ≠ 48) :
    admittedExtent (.reply c tie) a n = some .value := by
  simp [admittedExtent, header, h, ne]

/-- Response header: `P = H = 48` with `E ≠ H` is a provisional header-only response. -/
theorem admittedExtent_reply_header (c : Rpc.Client) (tie : Rpc.Tenure) (a : Agreement)
    (ne : extent a 48 ≠ 48) : admittedExtent (.reply c tie) a 48 = some .header := by
  have ne' : ¬ (48 = extent a 48) := fun e => ne e.symm
  simp [admittedExtent, header, ne']

/-- A response extent that is neither `E` nor `H` is refused. -/
theorem admittedExtent_reply_refused (c : Rpc.Client) (tie : Rpc.Tenure) (a : Agreement)
    (n : Nat) (h : n ≠ extent a 48) (h48 : n ≠ 48) :
    admittedExtent (.reply c tie) a n = none := by
  simp [admittedExtent, header, h, h48]

/-- `tie` is produced for exactly a response route with `P = E = H = 48`. -/
theorem admittedExtent_tie_iff (m : Mode) (a : Agreement) (n : Nat) :
    admittedExtent m a n = some .tie ↔
      (∃ c tie, m = .reply c tie) ∧ n = 48 ∧ extent a 48 = 48 := by
  cases m with
  | plain =>
    simp only [admittedExtent]
    constructor
    · intro h
      split at h <;> cases h
    · rintro ⟨⟨c, tie, h⟩, -⟩
      cases h
  | ingress t =>
    simp only [admittedExtent]
    constructor
    · intro h
      split at h <;> cases h
    · rintro ⟨⟨c, tie, h⟩, -⟩
      cases h
  | reply c tie =>
    simp only [admittedExtent, header]
    constructor
    · intro h
      by_cases hn : n = extent a 48
      · by_cases he : extent a 48 = 48
        · exact ⟨⟨c, tie, rfl⟩, by omega, he⟩
        · simp [hn, he] at h
      · by_cases h48 : n = 48
        · subst h48
          simp [hn] at h
        · simp [hn, h48] at h
    · rintro ⟨-, hn, he⟩
      simp [hn, he]

/-- `header` is produced for exactly a response route with `P = H = 48` and `E ≠ H`. -/
theorem admittedExtent_header_iff (m : Mode) (a : Agreement) (n : Nat) :
    admittedExtent m a n = some .header ↔
      (∃ c tie, m = .reply c tie) ∧ n = 48 ∧ extent a 48 ≠ 48 := by
  cases m with
  | plain =>
    simp only [admittedExtent]
    constructor
    · intro h
      split at h <;> cases h
    · rintro ⟨⟨c, tie, h⟩, -⟩
      cases h
  | ingress t =>
    simp only [admittedExtent]
    constructor
    · intro h
      split at h <;> cases h
    · rintro ⟨⟨c, tie, h⟩, -⟩
      cases h
  | reply c tie =>
    simp only [admittedExtent, header]
    constructor
    · intro h
      by_cases hn : n = extent a 48
      · by_cases he : extent a 48 = 48 <;> simp [hn, he] at h
      · by_cases h48 : n = 48
        · exact ⟨⟨c, tie, rfl⟩, h48, by omega⟩
        · simp [hn, h48] at h
    · rintro ⟨-, hn, he⟩
      have ne' : ¬ (48 = extent a 48) := fun e => he e.symm
      simp [hn, ne']

/-- A setup issue is reported first, before any frame field is examined. -/
theorem precopy_setup_refused (m : Mode) (a : Agreement) (f : Frame) (issue : SetupIssue)
    (h : setup a (header m) = some issue) : precopy m a f = .error (.setup issue) := by
  simp [precopy, h]
  rfl

/-- On the unprotected route an absent payload is refused as `missingPayload`, before any
identifier comparison. -/
theorem precopy_plain_missingPayload (a : Agreement) (f : Frame) (hSetup : setup a 0 = none)
    (absent : f.packet.present = false) : precopy .plain a f = .error .missingPayload := by
  simp [precopy, header, hSetup, absent]
  rfl

/-- On the unprotected route a present payload with another identifier is refused as
`encoding`. -/
theorem precopy_plain_wrong_encoding (a : Agreement) (f : Frame) (hSetup : setup a 0 = none)
    (present : f.packet.present = true) (bad : f.packet.encoding ≠ a.encoding) :
    precopy .plain a f = .error .encoding := by
  simp [precopy, header, hSetup, present, bad]
  rfl

/-- Illegal source access or an ineligible path is refused as `storage`, before the extent
comparison. -/
theorem precopy_storage_refused (m : Mode) (a : Agreement) (f : Frame)
    (hSetup : setup a (header m) = none)
    (hExit : header m = 0 → f.packet.present = true ∧ f.packet.encoding = a.encoding)
    (bad : storageOK a f = false ∨ permitted a.path a f = false) :
    precopy m a f = .error .storage := by
  by_cases h0 : header m = 0
  · obtain ⟨hp, he⟩ := hExit h0
    rw [h0] at hSetup
    rcases bad with bad | bad <;> simp [precopy, h0, hSetup, hp, he, bad] <;> rfl
  · rcases bad with bad | bad <;> simp [precopy, h0, hSetup, bad] <;> rfl

/-- An extent outside the admitted set is refused as `length`, after legal access. -/
theorem precopy_length_refused (m : Mode) (a : Agreement) (f : Frame)
    (hSetup : setup a (header m) = none)
    (hExit : header m = 0 → f.packet.present = true ∧ f.packet.encoding = a.encoding)
    (hStore : storageOK a f = true) (hPerm : permitted a.path a f = true)
    (hX : admittedExtent m a f.packet.bytes.length = none) :
    precopy m a f = .error .length := by
  by_cases h0 : header m = 0
  · obtain ⟨hp, he⟩ := hExit h0
    rw [h0] at hSetup
    simp [precopy, h0, hSetup, hp, he, hStore, hPerm, hX]
    rfl
  · simp [precopy, h0, hSetup, hStore, hPerm, hX]
    rfl

/-- Finishing always releases the slot, on success and on every failure. -/
theorem emitValue_releases (a : Agreement) (s : Sender) (rpc : Bool) (body : Bytes) :
    (emitValue a s rpc body).1 = {s with busy := false} := rfl

/-- Finishing without a reservation fails as `idle`. -/
theorem emitValue_idle (a : Agreement) (s : Sender) (rpc : Bool) (body : Bytes)
    (h : reserved s = none) : (emitValue a s rpc body).2 = .error .idle := by
  simp [emitValue, h]
  rfl

/-- A reserved encode on a route with a setup issue fails as `encoding`. -/
theorem emitValue_setup_issue (a : Agreement) (s : Sender) (rpc : Bool) (body : Bytes)
    (o : Origin) (h : reserved s = some o)
    (bad : (setup a (if rpc then 48 else 32)).isSome = true) :
    (emitValue a s rpc body).2 = .error .encoding := by
  simp [emitValue, h, bad]
  rfl

/-- Body length boundary: any length other than the agreed size, including one octet more or
fewer, fails as `encoding`. -/
theorem emitValue_wrong_length (a : Agreement) (s : Sender) (rpc : Bool) (body : Bytes)
    (o : Origin) (h : reserved s = some o) (bad : body.length ≠ a.expected.size) :
    (emitValue a s rpc body).2 = .error .encoding := by
  simp [emitValue, h, bad]
  rfl

/-- The failure vocabulary is closed: finishing reports only `idle` or `encoding`. -/
theorem emitValue_error_closed (a : Agreement) (s : Sender) (rpc : Bool) (body : Bytes)
    (e : SendError) (h : (emitValue a s rpc body).2 = .error e) : e = .idle ∨ e = .encoding := by
  cases hr : reserved s with
  | none =>
    rw [emitValue_idle a s rpc body hr] at h
    cases h
    exact Or.inl rfl
  | some o =>
    by_cases bad : (setup a (if rpc then 48 else 32)).isSome = true
    · rw [emitValue_setup_issue a s rpc body o hr bad] at h
      cases h
      exact Or.inr rfl
    · by_cases len : body.length = a.expected.size
      · simp [emitValue, hr, bad, len] at h
        cases h
      · rw [emitValue_wrong_length a s rpc body o hr len] at h
        cases h
        exact Or.inr rfl

/-- A reserved encode of an exact-size body on a valid route succeeds with the origin header,
the CRC over header and released spans, the alignment padding, and the padding-zeroed body. -/
theorem emitValue_emits (a : Agreement) (s : Sender) (rpc : Bool) (body : Bytes) (o : Origin)
    (h : reserved s = some o) (valid : setup a (if rpc then 48 else 32) = none)
    (len : body.length = a.expected.size) :
    ∃ front inner, (emitValue a s rpc body).2 =
        .ok (front ++ writeBE 8 (crc (front ++ meaningful a (if rpc then 48 else 32)
          (List.replicate (if rpc then 48 else 32) 0 ++ inner))).toNat ++ inner) ∧
      front = originHeader o (.ofNat 32 (extent a (if rpc then 48 else 32))) rpc ∧
      inner = List.replicate
        (offset a (if rpc then 48 else 32) - (if rpc then 48 else 32)) 0 ++
        emitNative a.expected (some body) := by
  refine ⟨_, _, ?_, rfl, rfl⟩
  simp [emitValue, h, valid, len]
  rfl

/-- A bound sender is a declared member, so the hardened wire order (membership, integrity,
then source binding) passes its membership gate. -/
private theorem member_of_bound {p : Plan} {s : RawSource} {n : Numbers}
    (hb : bindSource p s = .bound n) : member p s = true := by
  cases hm : member p s
  · simp [bindSource, hm] at hb
  · rfl

/-- A sender outside the declared-sender membership is refused as `metadata` before any
integrity check or replay transaction. -/
theorem ingress_nonmember (t : Replay.Table) (a : Agreement) (pkt : Rpc.Packet)
    (h : member t.plan pkt.sender = false) : ingress t a pkt = reject .metadata := by
  simp [ingress, h]

/-- A member's frame failing framing, method or CRC is refused as `wire corrupt` whatever its
source binding or Data-ID (`req~wire-e2e-corrupt-first~1`). -/
theorem ingress_corrupt_first (t : Replay.Table) (a : Agreement) (pkt : Rpc.Packet)
    (hm : member t.plan pkt.sender = true)
    (bad : integrity (Replay.incoming t.plan.key) pkt.bytes
      (meaningful a (headerSize (Replay.incoming t.plan.key)) pkt.bytes) true = false) :
    ingress t a pkt = reject (.wire .corrupt) := by
  simp [ingress, hm, bad]

/-- An intact member frame whose source binds no derived numbers is refused as an undeclared
Data-ID when it names one outside the route's declared IDs, and as `metadata` otherwise
(`req~wire-e2e-undeclared-before-mismatch~1`). -/
theorem ingress_unbound_intact (t : Replay.Table) (a : Agreement) (pkt : Rpc.Packet)
    (hm : member t.plan pkt.sender = true)
    (intact : integrity (Replay.incoming t.plan.key) pkt.bytes
      (meaningful a (headerSize (Replay.incoming t.plan.key)) pkt.bytes) true = true)
    (h : ∀ n, bindSource t.plan pkt.sender ≠ .bound n) :
    ingress t a pkt =
      reject ((unboundFault t.plan (field pkt.bytes 0 4)).elim .metadata .wire) := by
  cases hb : bindSource t.plan pkt.sender with
  | bound n => exact absurd hb (h n)
  | _ => simp [ingress, hm, intact, hb]

/-- A sender that does not bind to derived numbers is refused with no replay transaction: as
`metadata` outside membership, as `wire corrupt` on a corrupt frame, and otherwise by the
unbound-source fault. -/
theorem ingress_unbound (t : Replay.Table) (a : Agreement) (pkt : Rpc.Packet)
    (h : ∀ n, bindSource t.plan pkt.sender ≠ .bound n) :
    ingress t a pkt = reject .metadata ∨ ingress t a pkt = reject (.wire .corrupt) ∨
      ingress t a pkt =
        reject ((unboundFault t.plan (field pkt.bytes 0 4)).elim .metadata .wire) := by
  cases hm : member t.plan pkt.sender
  · exact .inl (ingress_nonmember t a pkt hm)
  · cases hi : integrity (Replay.incoming t.plan.key) pkt.bytes
      (meaningful a (headerSize (Replay.incoming t.plan.key)) pkt.bytes) true
    · exact .inr (.inl (ingress_corrupt_first t a pkt hm hi))
    · exact .inr (.inr (ingress_unbound_intact t a pkt hm hi h))

/-- A bound sender whose frame fails framing, method or CRC is refused as `wire corrupt`, with
no replay transaction. -/
theorem ingress_corrupt (t : Replay.Table) (a : Agreement) (pkt : Rpc.Packet) (n : Numbers)
    (hb : bindSource t.plan pkt.sender = .bound n)
    (bad : integrity (Replay.incoming t.plan.key) pkt.bytes
      (meaningful a (headerSize (Replay.incoming t.plan.key)) pkt.bytes) true = false) :
    ingress t a pkt = reject (.wire .corrupt) := by
  simp [ingress, member_of_bound hb, bad]

/-- An intact frame whose Data-ID is undeclared or mismatched is refused with that exact wire
fault, with no replay transaction. -/
theorem ingress_wrong_id (t : Replay.Table) (a : Agreement) (pkt : Rpc.Packet) (n : Numbers)
    (why : Fault) (hb : bindSource t.plan pkt.sender = .bound n)
    (intact : integrity (Replay.incoming t.plan.key) pkt.bytes
      (meaningful a (headerSize (Replay.incoming t.plan.key)) pkt.bytes) true = true)
    (id : classifyID n (field pkt.bytes 0 4) = some why) :
    ingress t a pkt = reject (.wire why) := by
  simp [ingress, member_of_bound hb, hb, intact, id]

/-- An ineligible sender policy, or one for another route kind, is refused as `metadata` before
any replay transaction. -/
theorem ingress_policy_refused (t : Replay.Table) (a : Agreement) (pkt : Rpc.Packet)
    (n : Numbers) (hb : bindSource t.plan pkt.sender = .bound n)
    (intact : integrity (Replay.incoming t.plan.key) pkt.bytes
      (meaningful a (headerSize (Replay.incoming t.plan.key)) pkt.bytes) true = true)
    (id : classifyID n (field pkt.bytes 0 4) = none)
    (bad : Replay.eligible (t.policy n.expected) = false ∨
      Replay.onRoute t.plan.key (t.policy n.expected).route = false) :
    ingress t a pkt = reject .metadata := by
  rcases bad with bad | bad <;> simp [ingress, member_of_bound hb, hb, intact, id, bad] <;> rfl

/-- After the wire checks the replay transaction always runs, and its receipt is reported
whatever the verdict. -/
theorem ingress_transacts (t : Replay.Table) (a : Agreement) (pkt : Rpc.Packet) (n : Numbers)
    (hb : bindSource t.plan pkt.sender = .bound n)
    (intact : integrity (Replay.incoming t.plan.key) pkt.bytes
      (meaningful a (headerSize (Replay.incoming t.plan.key)) pkt.bytes) true = true)
    (id : classifyID n (field pkt.bytes 0 4) = none)
    (eligible : Replay.eligible (t.policy n.expected) = true)
    (routed : Replay.onRoute t.plan.key (t.policy n.expected).route = true) :
    (ingress t a pkt).update = some (Replay.transact t n.expected (stamp pkt.bytes)) := by
  simp [ingress, member_of_bound hb, hb, intact, id, eligible, routed]

/-- A committed replay refusal is reported under its exact cause. -/
theorem ingress_replay_refused (t : Replay.Table) (a : Agreement) (pkt : Rpc.Packet)
    (n : Numbers) (j : Replay.Result) (why : Replay.Cause)
    (hb : bindSource t.plan pkt.sender = .bound n)
    (intact : integrity (Replay.incoming t.plan.key) pkt.bytes
      (meaningful a (headerSize (Replay.incoming t.plan.key)) pkt.bytes) true = true)
    (id : classifyID n (field pkt.bytes 0 4) = none)
    (eligible : Replay.eligible (t.policy n.expected) = true)
    (routed : Replay.onRoute t.plan.key (t.policy n.expected).route = true)
    (committed : (Replay.transact t n.expected (stamp pkt.bytes)).stage = .committed j)
    (refused : j.refusal = some why) :
    (ingress t a pkt).outcome = .error (.replay why) := by
  simp [ingress, member_of_bound hb, hb, intact, id, eligible, routed, committed, refused]

/-- A transaction that did not commit is reported as replay contention, never as a Value. -/
theorem ingress_contended (t : Replay.Table) (a : Agreement) (pkt : Rpc.Packet) (n : Numbers)
    (hb : bindSource t.plan pkt.sender = .bound n)
    (intact : integrity (Replay.incoming t.plan.key) pkt.bytes
      (meaningful a (headerSize (Replay.incoming t.plan.key)) pkt.bytes) true = true)
    (id : classifyID n (field pkt.bytes 0 4) = none)
    (eligible : Replay.eligible (t.policy n.expected) = true)
    (routed : Replay.onRoute t.plan.key (t.policy n.expected).route = true)
    (pending : ∀ j, (Replay.transact t n.expected (stamp pkt.bytes)).stage ≠ .committed j) :
    (ingress t a pkt).outcome = .error (.replay .contended) := by
  simp only [ingress, member_of_bound hb, hb, intact, id, eligible, routed]
  cases hs : (Replay.transact t n.expected (stamp pkt.bytes)).stage with
  | committed j => exact absurd hs (pending j)
  | _ => rfl

/-- A committed acceptance exposes the Value label of the sender's own route kind. -/
theorem ingress_accepts (t : Replay.Table) (a : Agreement) (pkt : Rpc.Packet) (n : Numbers)
    (j : Replay.Result) (hb : bindSource t.plan pkt.sender = .bound n)
    (intact : integrity (Replay.incoming t.plan.key) pkt.bytes
      (meaningful a (headerSize (Replay.incoming t.plan.key)) pkt.bytes) true = true)
    (id : classifyID n (field pkt.bytes 0 4) = none)
    (eligible : Replay.eligible (t.policy n.expected) = true)
    (routed : Replay.onRoute t.plan.key (t.policy n.expected).route = true)
    (committed : (Replay.transact t n.expected (stamp pkt.bytes)).stage = .committed j)
    (accepted : j.refusal = none) :
    (ingress t a pkt).outcome =
      .ok (if (t.policy n.expected).route = .topic then .topicValue else .requestValue) := by
  simp [ingress, member_of_bound hb, hb, intact, id, eligible, routed, committed, accepted]

/-- A response sender outside the declared-sender membership is refused as `metadata` before
any length or integrity check. -/
theorem verifyReplyWire_nonmember (c : Rpc.Client) (a : Agreement) (pkt : Rpc.Packet)
    (h : member c.plan pkt.sender = false) : verifyReplyWire c a pkt = reject .metadata := by
  simp [verifyReplyWire, h]

/-- An intact member response whose source binds no derived numbers is refused as an undeclared
Data-ID when it names one outside the route's declared IDs, and as `metadata` otherwise. -/
theorem verifyReplyWire_unbound_intact (c : Rpc.Client) (a : Agreement) (pkt : Rpc.Packet)
    (br : Branch) (hm : member c.plan pkt.sender = true)
    (sel : selectResponse (extent a 48) pkt.bytes = some br)
    (intact : integrity .response pkt.bytes
      (if br = .value then meaningful a 48 pkt.bytes else [])
      (decide (br = .value ↔ field pkt.bytes 29 1 = 0)) = true)
    (h : ∀ n, bindSource c.plan pkt.sender ≠ .bound n) :
    verifyReplyWire c a pkt =
      reject ((unboundFault c.plan (field pkt.bytes 0 4)).elim .metadata .wire) := by
  have intact' := intact
  simp only [Bool.decide_iff_dist] at intact'
  cases hb : bindSource c.plan pkt.sender with
  | bound n => exact absurd hb (h n)
  | _ => simp [verifyReplyWire, hm, sel, intact', hb]

/-- A response sender that does not bind to derived numbers is never accepted: it is refused as
`metadata` outside membership, and otherwise as `length`, `wire corrupt` or by the
unbound-source fault. -/
theorem verifyReplyWire_unbound (c : Rpc.Client) (a : Agreement) (pkt : Rpc.Packet)
    (h : ∀ n, bindSource c.plan pkt.sender ≠ .bound n) :
    verifyReplyWire c a pkt = reject .metadata ∨ verifyReplyWire c a pkt = reject .length ∨
      verifyReplyWire c a pkt = reject (.wire .corrupt) ∨
      verifyReplyWire c a pkt =
        reject ((unboundFault c.plan (field pkt.bytes 0 4)).elim .metadata .wire) := by
  cases hm : member c.plan pkt.sender
  · exact .inl (verifyReplyWire_nonmember c a pkt hm)
  · cases hs : selectResponse (extent a 48) pkt.bytes with
    | none => exact .inr (.inl (by simp [verifyReplyWire, hm, hs]))
    | some br =>
      cases hi : integrity .response pkt.bytes
          (if br = .value then meaningful a 48 pkt.bytes else [])
          (decide (br = .value ↔ field pkt.bytes 29 1 = 0))
      · have hi' := hi
        simp only [Bool.decide_iff_dist] at hi'
        exact .inr (.inr (.inl (by simp [verifyReplyWire, hm, hs, hi'])))
      · exact .inr (.inr (.inr (verifyReplyWire_unbound_intact c a pkt br hm hs hi h)))

/-- A bound response whose length is neither `E` nor `H` is refused as `length`, before any
integrity check. -/
theorem verifyReplyWire_length (c : Rpc.Client) (a : Agreement) (pkt : Rpc.Packet)
    (n : Numbers) (hb : bindSource c.plan pkt.sender = .bound n)
    (bad : selectResponse (extent a 48) pkt.bytes = none) :
    verifyReplyWire c a pkt = reject .length := by
  simp [verifyReplyWire, member_of_bound hb, bad]

/-- A response failing framing, the result-row rule or CRC on its own branch is refused as
`wire corrupt`. -/
theorem verifyReplyWire_corrupt (c : Rpc.Client) (a : Agreement) (pkt : Rpc.Packet)
    (n : Numbers) (br : Branch) (hb : bindSource c.plan pkt.sender = .bound n)
    (sel : selectResponse (extent a 48) pkt.bytes = some br)
    (bad : integrity .response pkt.bytes (if br = .value then meaningful a 48 pkt.bytes else [])
      (decide (br = .value ↔ field pkt.bytes 29 1 = 0)) = false) :
    verifyReplyWire c a pkt = reject (.wire .corrupt) := by
  have bad' := bad
  simp only [Bool.decide_iff_dist] at bad'
  simp [verifyReplyWire, member_of_bound hb, sel, bad']

/-- An intact response whose Data-ID is undeclared or mismatched is refused with that exact
wire fault. -/
theorem verifyReplyWire_wrong_id (c : Rpc.Client) (a : Agreement) (pkt : Rpc.Packet)
    (n : Numbers) (br : Branch) (why : Fault) (hb : bindSource c.plan pkt.sender = .bound n)
    (sel : selectResponse (extent a 48) pkt.bytes = some br)
    (intact : integrity .response pkt.bytes
      (if br = .value then meaningful a 48 pkt.bytes else [])
      (decide (br = .value ↔ field pkt.bytes 29 1 = 0)) = true)
    (id : classifyID n (field pkt.bytes 0 4) = some why) :
    verifyReplyWire c a pkt = reject (.wire why) := by
  have intact' := intact
  simp only [Bool.decide_iff_dist] at intact'
  simp [verifyReplyWire, member_of_bound hb, hb, sel, intact', id]

/-- An echoed client Data-ID other than this client's is refused as `misaddressed`. -/
theorem verifyReplyWire_misaddressed (c : Rpc.Client) (a : Agreement) (pkt : Rpc.Packet)
    (n : Numbers) (br : Branch) (hb : bindSource c.plan pkt.sender = .bound n)
    (sel : selectResponse (extent a 48) pkt.bytes = some br)
    (intact : integrity .response pkt.bytes
      (if br = .value then meaningful a 48 pkt.bytes else [])
      (decide (br = .value ↔ field pkt.bytes 29 1 = 0)) = true)
    (id : classifyID n (field pkt.bytes 0 4) = none)
    (echo : Rpc.checkEcho ⟨c.clientID, c.sent, pkt.outer⟩ pkt.bytes = some .misaddressed) :
    verifyReplyWire c a pkt = reject .misaddressed := by
  have intact' := intact
  simp only [Bool.decide_iff_dist] at intact'
  simp [verifyReplyWire, member_of_bound hb, hb, sel, intact', id, echo]

/-- An echoed incarnation other than the outstanding request's is refused as `stale`. -/
theorem verifyReplyWire_stale (c : Rpc.Client) (a : Agreement) (pkt : Rpc.Packet)
    (n : Numbers) (br : Branch) (hb : bindSource c.plan pkt.sender = .bound n)
    (sel : selectResponse (extent a 48) pkt.bytes = some br)
    (intact : integrity .response pkt.bytes
      (if br = .value then meaningful a 48 pkt.bytes else [])
      (decide (br = .value ↔ field pkt.bytes 29 1 = 0)) = true)
    (id : classifyID n (field pkt.bytes 0 4) = none)
    (echo : Rpc.checkEcho ⟨c.clientID, c.sent, pkt.outer⟩ pkt.bytes = some .stale) :
    verifyReplyWire c a pkt = reject .stale := by
  have intact' := intact
  simp only [Bool.decide_iff_dist] at intact'
  simp [verifyReplyWire, member_of_bound hb, hb, sel, intact', id, echo]

/-- An echoed request counter other than the outstanding request's is refused as `wrongCall`. -/
theorem verifyReplyWire_wrongCall (c : Rpc.Client) (a : Agreement) (pkt : Rpc.Packet)
    (n : Numbers) (br : Branch) (hb : bindSource c.plan pkt.sender = .bound n)
    (sel : selectResponse (extent a 48) pkt.bytes = some br)
    (intact : integrity .response pkt.bytes
      (if br = .value then meaningful a 48 pkt.bytes else [])
      (decide (br = .value ↔ field pkt.bytes 29 1 = 0)) = true)
    (id : classifyID n (field pkt.bytes 0 4) = none)
    (echo : Rpc.checkEcho ⟨c.clientID, c.sent, pkt.outer⟩ pkt.bytes = some .wrongCall) :
    verifyReplyWire c a pkt = reject .wrongCall := by
  have intact' := intact
  simp only [Bool.decide_iff_dist] at intact'
  simp [verifyReplyWire, member_of_bound hb, hb, sel, intact', id, echo]

/-- A status echo that differs from the outer status is refused as `outerStatus`. -/
theorem verifyReplyWire_outerStatus (c : Rpc.Client) (a : Agreement) (pkt : Rpc.Packet)
    (n : Numbers) (br : Branch) (hb : bindSource c.plan pkt.sender = .bound n)
    (sel : selectResponse (extent a 48) pkt.bytes = some br)
    (intact : integrity .response pkt.bytes
      (if br = .value then meaningful a 48 pkt.bytes else [])
      (decide (br = .value ↔ field pkt.bytes 29 1 = 0)) = true)
    (id : classifyID n (field pkt.bytes 0 4) = none)
    (echo : Rpc.checkEcho ⟨c.clientID, c.sent, pkt.outer⟩ pkt.bytes = some .outerStatus) :
    verifyReplyWire c a pkt = reject .outerStatus := by
  have intact' := intact
  simp only [Bool.decide_iff_dist] at intact'
  simp [verifyReplyWire, member_of_bound hb, hb, sel, intact', id, echo]

/-- A fully verified response is labelled by its result octet alone: `0` Value, `1` failed,
`2` final control and anything else advisory control. -/
theorem verifyReplyWire_accepts (c : Rpc.Client) (a : Agreement) (pkt : Rpc.Packet)
    (n : Numbers) (br : Branch) (hb : bindSource c.plan pkt.sender = .bound n)
    (sel : selectResponse (extent a 48) pkt.bytes = some br)
    (intact : integrity .response pkt.bytes
      (if br = .value then meaningful a 48 pkt.bytes else [])
      (decide (br = .value ↔ field pkt.bytes 29 1 = 0)) = true)
    (id : classifyID n (field pkt.bytes 0 4) = none)
    (echo : Rpc.checkEcho ⟨c.clientID, c.sent, pkt.outer⟩ pkt.bytes = none) :
    verifyReplyWire c a pkt =
      {outcome := .ok (match field pkt.bytes 29 1 with
        | 0 => Shape.responseValue
        | 1 => .failed
        | 2 => .finalControl
        | _ => .advisoryControl)} := by
  have intact' := intact
  simp only [Bool.decide_iff_dist] at intact'
  simp [verifyReplyWire, member_of_bound hb, hb, sel, intact', id, echo]
  generalize field pkt.bytes 29 1 = r
  rcases r with _ | _ | _ | r <;> rfl

/-- The response wire stage never runs a replay transaction and never charges on its own. -/
theorem verifyReplyWire_no_update (c : Rpc.Client) (a : Agreement) (pkt : Rpc.Packet) :
    (verifyReplyWire c a pkt).update = none ∧ (verifyReplyWire c a pkt).charge = none := by
  unfold verifyReplyWire
  simp only [Id.run]
  repeat' split
  all_goals exact ⟨rfl, rfl⟩

/-- A passed native inspection always records the staged extent with the judged image. -/
theorem inspectArrival_ok_admission (m : Mode) (a : Agreement) (f : Frame)
    (ok : Screened m a f) (shape : Shape)
    (h : (inspectArrival m a f ok).outcome = .ok shape) :
    ∃ x, precopy m a f = .ok x ∧
      (inspectArrival m a f ok).admission = some (x, f.packet.bytes) := by
  cases hp : precopy m a f with
  | error why =>
    simp only [inspectArrival, hp] at h
    split at h <;> cases h
  | ok x => exact ⟨x, rfl, by simp [inspectArrival, hp]⟩

/-- A passed screen always carries the staged extent with the judged image, so a verified
response label is never reported without its bytes. -/
theorem screened_ok_admission (m : Mode) (a : Agreement) (f : Frame) (p : Plan)
    (time : Unit → Bool) (late : Unit → Refusal) (shape : Shape)
    (h : (screened m a f p time late).outcome = .ok shape) :
    (screened m a f p time late).admission.map (·.2) = some f.packet.bytes := by
  revert h
  unfold screened
  dsimp only
  split
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h
    obtain ⟨x, -, hx⟩ := inspectArrival_ok_admission m a f _ shape h
    simp [hx]

/-- An arrival for another tenure is refused as `tie`, leaving the call exactly as it was. -/
theorem timedReply_untied (c : Rpc.Client) (tie : Rpc.Tenure) (a : Agreement) (f : Frame)
    (now : Option Nat) (op : Unit → Bool) (created ttl : Option Nat)
    (h : Rpc.correlate c tie = none) :
    timedReply c tie a f now op created ttl = {reject .tie with client := some {call := c}} := by
  simp [timedReply, h]

/-- A tied arrival keeps the screen's own verdict, gates, admission, and (when the wall clock
succeeded) its charge; on wall-clock failure (`now = none`) no refusal charge is posted. -/
theorem timedReply_screen_verdict (c : Rpc.Client) (tie : Rpc.Tenure) (a : Agreement)
    (f : Frame) (now : Option Nat) (op : Unit → Bool) (created ttl : Option Nat)
    (token : Rpc.Claim c) (tied : Rpc.correlate c tie = some token) :
    let r := screened (.reply c tie) a f c.plan
      (fun _ => Rpc.timeVerdict c.deadline ⟨now, created, ttl, op ()⟩ == .onTime)
      (fun _ => lateRefusal (Rpc.timeVerdict c.deadline ⟨now, created, ttl, op ()⟩))
    (timedReply c tie a f now op created ttl).outcome = r.outcome ∧
      (timedReply c tie a f now op created ttl).gates = r.gates ∧
      (timedReply c tie a f now op created ttl).charge = (if now.isNone then none else r.charge) ∧
      (timedReply c tie a f now op created ttl).admission = r.admission := by
  simp [timedReply, tied]

/-- A refused tied arrival completes nothing and steps the call due-first with the refusal's own
call cause. -/
theorem timedReply_refused (c : Rpc.Client) (tie : Rpc.Tenure) (a : Agreement) (f : Frame)
    (now : Option Nat) (op : Unit → Bool) (created ttl : Option Nat) (token : Rpc.Claim c)
    (why : Refusal) (tied : Rpc.correlate c tie = some token)
    (h : (screened (.reply c tie) a f c.plan
      (fun _ => Rpc.timeVerdict c.deadline ⟨now, created, ttl, op ()⟩ == .onTime)
      (fun _ => lateRefusal (Rpc.timeVerdict c.deadline ⟨now, created, ttl, op ()⟩))).outcome =
        .error why) :
    (timedReply c tie a f now op created ttl).outcome = .error why ∧
      (timedReply c tie a f now op created ttl).completion = none ∧
      (timedReply c tie a f now op created ttl).client =
        some (Rpc.stepDueFirst c now (.arrival token
          (.error (callCause why) : Except Rpc.Failure (Rpc.Outcome Shape)))) := by
  simp [timedReply, tied, h, Except.toOption]

/-- A storage refusal of a tied arrival reaches the call as the `storage` failure, never as
another cause. -/
theorem timedReply_storage_refused (c : Rpc.Client) (tie : Rpc.Tenure) (a : Agreement)
    (f : Frame) (now : Option Nat) (op : Unit → Bool) (created ttl : Option Nat)
    (token : Rpc.Claim c) (tied : Rpc.correlate c tie = some token)
    (h : (screened (.reply c tie) a f c.plan
      (fun _ => Rpc.timeVerdict c.deadline ⟨now, created, ttl, op ()⟩ == .onTime)
      (fun _ => lateRefusal (Rpc.timeVerdict c.deadline ⟨now, created, ttl, op ()⟩))).outcome =
        .error .storage) :
    (timedReply c tie a f now op created ttl).client =
      some (Rpc.stepDueFirst c now (.arrival token
        (.error .storage : Except Rpc.Failure (Rpc.Outcome Shape)))) :=
  (timedReply_refused c tie a f now op created ttl token .storage tied h).2.2

/-- A verified tied arrival completes with the outcome built from the judged image: the
defensive `storage` fallback for a verified label without an image is unreachable. -/
theorem timedReply_completes (c : Rpc.Client) (tie : Rpc.Tenure) (a : Agreement) (f : Frame)
    (now : Option Nat) (op : Unit → Bool) (created ttl : Option Nat) (token : Rpc.Claim c)
    (shape : Shape) (tied : Rpc.correlate c tie = some token)
    (h : (screened (.reply c tie) a f c.plan
      (fun _ => Rpc.timeVerdict c.deadline ⟨now, created, ttl, op ()⟩ == .onTime)
      (fun _ => lateRefusal (Rpc.timeVerdict c.deadline ⟨now, created, ttl, op ()⟩))).outcome =
        .ok shape) :
    (timedReply c tie a f now op created ttl).completion =
        some (Rpc.outcome f.packet shape none) ∧
      (timedReply c tie a f now op created ttl).client =
        some (Rpc.stepDueFirst c now (.arrival token (.ok (Rpc.outcome f.packet shape none)))) := by
  have img := screened_ok_admission _ a f c.plan _ _ shape h
  cases hadm : (screened (.reply c tie) a f c.plan
      (fun _ => Rpc.timeVerdict c.deadline ⟨now, created, ttl, op ()⟩ == .onTime)
      (fun _ => lateRefusal (Rpc.timeVerdict c.deadline ⟨now, created, ttl, op ()⟩))).admission with
  | none => simp [hadm] at img
  | some pair =>
    obtain ⟨x, image⟩ := pair
    simp only [hadm, Option.map_some, Option.some.injEq] at img
    subst img
    simp [timedReply, tied, h, hadm, Except.toOption]

/-! ## The claim-threaded timed reply -/

/-- The claim-threaded timed reply is observationally the timed reply: acquiring the claim,
judging under it and committing the held token due-first on the claimed state yield exactly the
report, client update and completion of `timedReply`. -/
theorem timedReplyClaimed_eq (c : Rpc.Client) (tie : Rpc.Tenure) (a : Agreement) (f : Frame)
    (now : Option Nat) (op : Unit → Bool) (created ttl : Option Nat) :
    timedReplyClaimed c tie a f now op created ttl = timedReply c tie a f now op created ttl := by
  cases h : Rpc.correlate c tie with
  | none => simp [timedReplyClaimed, timedReply, Rpc.acquireClaim, h]
  | some token =>
    simp only [timedReplyClaimed, timedReply, Rpc.acquireClaim_eq h, h,
      Rpc.commitHeldDueFirst_eq_stepDueFirst]
    rfl

/-- The claim-threaded reply returns a released claim on every tied arrival. -/
theorem timedReplyClaimed_releases (c : Rpc.Client) (tie : Rpc.Tenure) (a : Agreement)
    (f : Frame) (now : Option Nat) (op : Unit → Bool) (created ttl : Option Nat)
    (token : Rpc.Claim c) (tied : Rpc.correlate c tie = some token) :
    ((timedReplyClaimed c tie a f now op created ttl).client.map (·.call.claimed)) =
      some false := by
  simp only [timedReplyClaimed, Rpc.acquireClaim_eq tied]
  simp [Rpc.commitHeldDueFirst_arrival_releases]

/-- A tied arrival refused at storage on the claim-threaded path commits `.storage` due-first on
the claimed state, exactly as the held timed reply steps it. -/
theorem timedReplyClaimed_storage_refused (c : Rpc.Client) (tie : Rpc.Tenure) (a : Agreement)
    (f : Frame) (now : Option Nat) (op : Unit → Bool) (created ttl : Option Nat)
    (token : Rpc.Claim c) (tied : Rpc.correlate c tie = some token)
    (h : (screened (.reply c tie) a f c.plan
      (fun _ => Rpc.timeVerdict c.deadline ⟨now, created, ttl, op ()⟩ == .onTime)
      (fun _ => lateRefusal (Rpc.timeVerdict c.deadline ⟨now, created, ttl, op ()⟩))).outcome =
        .error .storage) :
    (timedReplyClaimed c tie a f now op created ttl).client =
      some (Rpc.commitHeldDueFirst (Rpc.claimed token) now (.arrival token.held
        (.error .storage : Except Rpc.Failure (Rpc.Outcome Shape)))) := by
  rw [timedReplyClaimed_eq, Rpc.commitHeldDueFirst_eq_stepDueFirst]
  exact timedReply_storage_refused c tie a f now op created ttl token tied h

/-- On wall-clock failure (`now = none`), `timedReply` never posts a refusal charge (even for a
non-member sender) and closes an open tied call without altering `last`. -/
theorem timedReply_clock_fail_uncharged (c : Rpc.Client) (tie : Rpc.Tenure) (a : Agreement)
    (f : Frame) (op : Unit → Bool) (created ttl : Option Nat) :
    (timedReply c tie a f none op created ttl).charge = none := by
  unfold timedReply
  cases Rpc.correlate c tie <;> simp [reject]

/-- A late or clock-failed arrival on an open tied call commits due-first timeout/clock failure
without clobbering `c.last`, even when the frame came from an undeclared non-member sender. -/
theorem timedReply_due_preserves_last (c : Rpc.Client) (tie : Rpc.Tenure) (a : Agreement)
    (f : Frame) (now : Option Nat) (op : Unit → Bool) (created ttl : Option Nat)
    (token : Rpc.Claim c) (tied : Rpc.correlate c tie = some token)
    (hopen : c.openCall = true) (hdue : now.all (fun t => c.deadline < t) = true) :
    ((timedReply c tie a f now op created ttl).client.map (·.call.last)) = some c.last ∧
      ((timedReply c tie a f now op created ttl).client.map (·.call.openCall)) = some false := by
  simp only [timedReply, tied]
  have hstep := fun (d : Except Rpc.Failure (Rpc.Outcome Shape)) =>
    Rpc.stepDueFirst_due_preserves_last token now d hopen hdue
  exact ⟨by simp [(hstep _).1], by simp [(hstep _).2]⟩

theorem nested_padding_zero (i : Identity) (xs : Bytes) (fs : List Leaf) (k : Nat)
    (good : i.structured) (shape : flatten [] 0 i.size i.layout = some fs)
    (size : xs.length = i.size) (inside : k < i.size) (pad : k ∉ readable fs) :
    (emitNative i (some xs))[k]? = some 0 := by
  simp [emitNative, good, shape, size, inside, pad]

theorem failed_native_clear (i : Identity) :
    emitNative i none = List.replicate i.size 0 := by
  unfold emitNative
  split <;> simp

private def padded : Identity :=
  ⟨"Nested", 8, 4, .field "outer" 0 8 4
    (.pair (.field "flag" 0 1 1 (.scalar .u8 1 1))
      (.field "value" 4 4 4 (.scalar .u32 1 4))), "v1", true⟩

#guard emitNative padded (some [1,170,170,170,2,3,4,5]) == [1,0,0,0,2,3,4,5]
#guard emitNative padded (some [1,85,85,85,2,3,4,5]) == [1,0,0,0,2,3,4,5]
#guard emitNative padded (some [1]) == List.replicate 8 0
#guard !({ padded with alignment := 6 } : Identity).structured
#guard !({ padded with layout := .empty } : Identity).structured
#guard !({ padded with layout := .field "inner" 2 4 2 (.scalar .u32 1 4) } : Identity).structured
#guard let a := Layout.field "a" 0 4 4 (.scalar .u32 1 4)
       (footprint 8 4 (.pair a a)).isNone

theorem recursive_layout (i : Identity) (ok : Identity.structured i) :
    0 < i.alignment ∧ i.size % i.alignment = 0 ∧
    (footprint i.size i.alignment i.layout).isSome := by
  simp only [Identity.structured, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ⟨ok.1.1.1, eq_of_beq ok.1.2, ok.2⟩

/-- `emitReply` zeroes every non-meaningful padding byte in a structured native response body,
so two caller buffers differing only in padding emit identical wire bytes. -/
theorem emitReply_zeroes_padding (a : Agreement) (r : Reply) (body : Bytes) (bs : Bytes)
    (fs : List Leaf) (k : Nat)
    (ok : emitReply a r (some body) = .ok bs)
    (hflat : flatten [] 0 a.expected.size a.expected.layout = some fs)
    (inside : k < a.expected.size) (pad : k ∉ readable fs) :
    bs[offset a 48 + k]? = some 0 := by
  unfold emitReply at ok
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at ok
  split at ok
  · cases ok
  · rename_i hset
    have hstruct : a.expected.structured = true := by
      cases hs : a.expected.structured with
      | true => rfl
      | false =>
        exfalso
        have h48 : supportedHeader 48 = true := rfl
        simp only [setup, setupFor, h48, hs, Bool.not_false, Bool.not_true, ↓reduceIte] at hset
        repeat' (split at hset; · simp at hset)
        simp at hset
    cases hcf : r.checkFields with
    | error _ => simp [hcf] at ok
    | ok _ =>
      simp only [hcf] at ok
      split at ok
      · cases ok
      · rename_i hlen
        have hlenEq : body.length = a.expected.size :=
          Classical.byContradiction fun h => hlen (Or.inr h)
        cases hr : replyHeader r (48 + (List.replicate (offset a 48 - 48) 0 ++
            emitNative a.expected (some body)).length) with
        | error _ => simp only [hr] at ok; cases ok
        | ok front =>
          simp only [hr] at ok
          injection ok with hbs
          subst hbs
          have hfrontLen : front.length = 40 := by
            unfold replyHeader at hr
            simp only [bind, Except.bind, pure, Except.pure, throw, throwThe,
              MonadExceptOf.throw] at hr
            repeat' split at hr
            all_goals try simp at hr
            all_goals (subst hr; simp)
          have halign : 0 < a.expected.alignment := (recursive_layout a.expected hstruct).1
          have hge : 48 ≤ offset a 48 := by
            unfold offset
            dsimp only
            have hdm := Nat.div_add_mod (48 + a.expected.alignment - 1) a.expected.alignment
            have hlt := Nat.mod_lt (48 + a.expected.alignment - 1) halign
            have hmul : ((48 + a.expected.alignment - 1) / a.expected.alignment) *
                a.expected.alignment =
                a.expected.alignment * ((48 + a.expected.alignment - 1) / a.expected.alignment) :=
              Nat.mul_comm _ _
            omega
          let pref := front ++
            writeBE 8 (crc (front ++
              meaningful a 48 (List.replicate 48 0 ++
                (List.replicate (offset a 48 - 48) 0 ++ emitNative a.expected (some body))))).toNat ++
            List.replicate (offset a 48 - 48) 0
          have hprefLen : pref.length = offset a 48 := by
            simp [pref, writeBE, hfrontLen, List.length_append]
            omega
          have hsplit : front ++
              writeBE 8 (crc (front ++
                meaningful a 48 (List.replicate 48 0 ++
                  (List.replicate (offset a 48 - 48) 0 ++ emitNative a.expected (some body))))).toNat ++
              (List.replicate (offset a 48 - 48) 0 ++ emitNative a.expected (some body)) =
              pref ++ emitNative a.expected (some body) := by
            simp [pref, List.append_assoc]
          simp only [Option.isSome_some, ↓reduceIte]
          rw [hsplit, List.getElem?_append_right (by omega),
            show offset a 48 + k - pref.length = k by omega]
          exact nested_padding_zero a.expected body fs k hstruct hflat hlenEq inside pad

-- Padding zeroing control for `emitReply`: differing caller padding bytes emit identical wire bytes.
#guard
  let agr : Agreement :=
    { route := "pad-reply", encoding := 0xf001, expected := padded, built := padded,
      path := .direct ⟨some 2, 1, false, 1⟩,
      peerGeneration := 1,
      deployment := ⟨some 0xf001, []⟩,
      release := some ⟨padded, 0xf001, [⟨0, 1⟩, ⟨4, 4⟩], NativeProfile.v1.name⟩,
      copyService := none }
  let r : Reply := ⟨0x12345678, 1, ⟨2, 3⟩, 0, .ok, 0⟩
  match emitReply agr r (some [1, 0xAA, 0xBB, 0xCC, 2, 3, 4, 5]),
        emitReply agr r (some [1, 0x00, 0x00, 0x00, 2, 3, 4, 5]) with
  | .ok a, .ok b => a == b
  | _, _ => false

end UPProtocol.Wires.Native
