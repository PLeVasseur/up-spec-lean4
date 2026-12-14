import UPProtocol.Spec.Wires.Native
import UPProtocol.Thm.Wires.Rpc

/-!
# Checked native layout and closed wire shapes

## Main definitions
setup validates the released layout. assess gates storage, selection, identity and protection.

## Main theorems
span_correspondence and selected_value connect meaningful bytes to protected shapes.

## up-spec References
* up-l1/wires/native/layout-and-abi.adoc (req~wire-native-agreement~2)
* up-l1/wires/e2e-profile-v1/native-profile-v1.adoc (req~wire-e2e-native-span-exact~1)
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

/-- Setup proves exact alignment of the released CRC positions with checked field positions. -/
theorem span_correspondence (a : Agreement) (h : Nat) (protectedRoute : h ≠ 0)
    (ok : setup a h = none) :
    ∃ r fs, a.release = some r ∧ flatten [] 0 a.expected.size a.expected.layout = some fs ∧
      a.built = r.identity ∧ r.encoding = a.encoding ∧ r.spans.flatMap positions = readable fs ∧
      r.profile = "e2e-native-v1" ∧ extent a h ≤ 8192 := by
  unfold setup at ok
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
    simp [complete] at good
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
    .direct ⟨some 2,2,true,2⟩,none⟩

/-- Both layouts pass setup. Prose has 56 physical and 45 CRC bytes, vectors 128 and 49. -/
theorem profile_geometries :
    let prose := geometry 8 4 [⟨0,1⟩,⟨4,4⟩]
    let pair := geometry 64 64 [⟨0,1⟩,⟨8,8⟩]
    setup prose 48 = none ∧ setup pair 48 = none ∧
    extent prose 48 = 56 ∧ 40 + (meaningful prose 48 (List.replicate 56 0)).length = 45 ∧
    extent pair 48 = 128 ∧ 40 + (meaningful pair 48 (List.replicate 128 0)).length = 49 := by
  refine ⟨?_,?_,by decide⟩
  all_goals
    simp (disch := decide) [setup,geometry,extent,offset,flatten,guard,complete,width,
      readable, List.mergeSort_of_pairwise, ite_eq_left] <;> decide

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

/-- Failed native correlation cannot charge the current call or run membership. -/
theorem bad_tie_unchanged (c : Rpc.Client) (t : Rpc.Tenure) (a : Agreement) (f : Frame)
    (now : Nat) (bad : t ≠ c.tenure) :
    receiveReply c t a f now = {reject .tie with client := some {call := c}} := by
  simp [receiveReply,timedReply,Rpc.correlate,bad]

/-- Neither a clock failure nor a storage fault may mask an absent raw member. -/
theorem reply_membership_first (c : Rpc.Client) (t : Rpc.Tenure) (a : Agreement) (f : Frame)
    (now : Option Nat) (op : Unit → Bool) (token : Rpc.Claim c)
    (ok : Rpc.correlate c t = some token) (missing : member c.plan f.packet.sender = false) :
    let r := timedReply c t a f now op
    r.gates = [.membership] ∧ r.charge = some (Rpc.debit c.plan.key .membership) ∧
      r.client = some {call := Rpc.refuse token .membership} := by
  simp [timedReply,ok,screened,Rpc.screen,missing,Rpc.Screen.trace,reject,callCause,Rpc.step,
    Rpc.Failure.chargesFrame]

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
    simp [screened,Rpc.screen,v,h,reject,Except.toOption]

/-- On a tied arrival, release the claim even on a refusal with deferred return. -/
theorem tied_releases (c : Rpc.Client) (t : Rpc.Tenure) (a : Agreement) (f : Frame)
    (now : Nat) (token : Rpc.Claim c) (ok : Rpc.correlate c t = some token) :
    ((receiveReply c t a f now).client.map (·.call.claimed)) = some false := by
  rw [receiveReply,timedReply,ok]
  dsimp only
  split
  · rename_i why _
    cases why <;> rfl
  · simp only [Rpc.step]
    split
    · cases Rpc.outcome f.packet _ none <;> rfl
    · rfl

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

end UPProtocol.Wires.Native
