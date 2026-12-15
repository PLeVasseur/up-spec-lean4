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

/-- Unsupported geometry is rejected before checking layouts or constructing byte lists. -/
theorem setup_header_refused (a : Agreement) (h : Nat) (bad : supportedHeader h = false) :
    setup a h = some ⟨a.route, a.expected.typeID, .header⟩ := by
  simp [setup, bad]

/-- Fixed path constraints, header family and alignment hold on every accepted route. -/
theorem setup_boundaries (a : Agreement) (h : Nat) (ok : setup a h = none) :
    (h = 0 ∨ h = 32 ∨ h = 48) ∧ a.expected.alignment ≠ 0 ∧ eligiblePath a h = true := by
  unfold setup at ok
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
  rcases family with rfl | rfl <;>
    simp [setup, supportedHeader, ← layout, align, registry, encoding, large]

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
    simp (disch := decide) [setup,geometry,extent,offset,flatten,guard,complete,width,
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
  simp [timedReply, tie, screened_expired, known, Rpc.timeVerdict, lateRefusal, reject,
    callCause, Rpc.Failure.chargesFrame, Rpc.step]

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
    (ok : Rpc.correlate c t = some token) (missing : member c.plan f.packet.sender = false) :
    let r := timedReply c t a f now op
    r.gates = [.membership] ∧ r.charge = some (Rpc.debit c.plan.key .membership) ∧
      r.client = some {call := Rpc.refuse token .membership} := by
  simp [timedReply,ok,screened_missing,missing,reject,callCause,Rpc.step]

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
  rw [receiveReply,timedReply,ok]
  dsimp only
  split
  · rename_i why _
    cases why <;> rfl
  · split
    · rename_i _ image _
      simp only [Rpc.step]
      split
      · cases Rpc.outcome {f.packet with bytes := image} _ none <;> rfl
      · rfl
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

-- ODD-B-B12: the named tuple check precedes body dispatch in the native producer.
#guard errOf (emitReply prose ⟨1, 1, ⟨0, 1⟩, 4, .ok, 0⟩ (some value8)) ==
  some (.fieldOutOfRange .result)
#guard errOf (emitReply prose ⟨1, 1, ⟨0, 1⟩, 1, .ok, 0⟩ none) == some (.fieldOutOfRange .status)
#guard errOf (emitReply prose ⟨1, 1, ⟨0, 1⟩, 2, .aborted, 0⟩ none) ==
  some (.fieldOutOfRange .refusalKind)
#guard errOf (emitReply prose ⟨1, 1, ⟨0, 1⟩, 1, .invalidArgument, 0⟩ (some value8)) ==
  some .response
#guard errOf (emitReply prose ⟨1, 1, ⟨0, 1⟩, 0, .ok, 0⟩ none) == some .response
#guard (emitReply prose ⟨1, 1, ⟨0, 1⟩, 0, .ok, 0⟩ (some value8)).isOk

-- ODD-B-B10 / P12: the shared registry check refuses protected native setup when the native
-- identifier is reused as a serialized inner identifier; an unrelated registry is accepted.
#guard setup {prose with deployment := ⟨some 0xf0e2, [(0xf006, ⟨0xf0e2, 3, 2, none, none⟩)]⟩}
  48 == some ⟨"RPC", "Padded", .identifier⟩
#guard setup {prose with deployment := ⟨some 0xf0e2, [(0xf006, ⟨0xf001, 3, 2, none, none⟩)]⟩}
  48 == none

-- PRECHECK B07: a definite 56-byte Value with no writer evidence on a copy route is refused by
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
  let i : Identity := ⟨"Extent", n, 8, .empty, "abi", true⟩
  { prose with expected := i, built := i, release := some ⟨i,prose.encoding,[],"e2e-native-v1"⟩ }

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

end UPProtocol.Wires.Native
