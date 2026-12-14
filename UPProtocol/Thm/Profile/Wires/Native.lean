import UPProtocol.Spec.Profile.Wires.Native
import UPProtocol.Thm.Profile.Wires.Rpc
import UPProtocol.Thm.Wires.Lease
import UPProtocol.Thm.Wires.Native

/-!
# Profile native integrity setup, one admission transition, value evidence and custody proofs

Proves:
* setup refusals by exact cause, preserved through admission.
* writer before alignment, unified counter bins, plain-mode charges.
* the replay receipt of the neutral ingress is preserved on every judged
  or contended outcome, on both paths.
* zero shared reads before admission, at most one bounded copy
  pass, image-only judgement after it, and `assessCopy` is the same transition as
  `assessProfile`.
* typed reads only through a validated image view.
* frame-only time refusals keep the call pending; a failed clock read is not charged.
* admitted storage is non-null and representable.
* no Value is accepted without complete evidence; an incomplete Value is refused,
  charged once and recorded on the open call.
* profile custody keeps revocation persistent and debits each frame once.

## Main theorems

* `setup_core_cause`, `setup_record_cause`, `precheck_preserves_setup_cause`
* `admitted_ingress_receipt`, `wire_stage_keeps_receipt`
* `precheck_zero_reads`, `admitted_reads_at_most_one`, `copy_single_pass`, `copy_image_only`
* `assess_copy_is_assess_profile`, `validate_image_checked`, `admitted_base_non_null`
* `assessed_value_complete`, `unchecked_value_refused_and_recorded`
* `custody_revocation_persists`, `profile_charge_at_most_once`.
-/

namespace UPProtocol.Profile.Wires.Native

open UPProtocol.Wires
open UPProtocol.Wires.E2E
open UPProtocol.Wires.Native
open UPProtocol.Profile.Wires.Rpc

/-! ## Setup -/

/-- A neutral setup failure is reported with its own neutral cause. -/
theorem setup_core_cause (ctx : ProfileContext) (a : Agreement) (h : Nat) (iss : SetupIssue)
    (hCore : Native.setup a h = some iss) :
    setupNativeProfile ctx a h = some ⟨a.route, a.expected.typeID, .core iss⟩ := by
  simp [setupNativeProfile, hCore]

/-- A domain, record or port refusal is reported with its exact cause. -/
theorem setup_record_cause (ctx : ProfileContext) (a : Agreement) (h : Nat)
    (c : IntegritySetupCause) (hCore : Native.setup a h = none)
    (hRec : recordChecks ctx a h = some c) :
    setupNativeProfile ctx a h = some ⟨a.route, a.expected.typeID, c⟩ := by
  simp [setupNativeProfile, hCore, hRec]

/-- A path refusal is reported with its exact cause. -/
theorem setup_path_cause (ctx : ProfileContext) (a : Agreement) (h : Nat)
    (c : IntegritySetupCause) (hCore : Native.setup a h = none)
    (hRec : recordChecks ctx a h = none) (hPath : pathChecks ctx a h = some c) :
    setupNativeProfile ctx a h = some ⟨a.route, a.expected.typeID, c⟩ := by
  simp [setupNativeProfile, hCore, hRec, hPath]

/-- A zero-size type outside the Rust-only native domain is refused. -/
theorem zero_size_outside_domain (ctx : ProfileContext) (a : Agreement) (h : Nat)
    (zero : a.expected.size = 0) (outside : ctx.domain = .outside) :
    recordChecks ctx a h = some (.domainExcluded true (hasUnion a.expected.layout)) := by
  simp [recordChecks, zero, outside]

/-- A protected route stating another profile name is refused. -/
theorem wrong_profile_name (ctx : ProfileContext) (a : Agreement) (h : Nat)
    (prot : h ≠ 0) (dom : ctx.domain = .rustOnly) (name : ctx.record.profile ≠ profileName) :
    recordChecks ctx a h = some (.profileName ctx.record.profile) := by
  simp [recordChecks, dom, prot, name]

/-- A reader demanding zero-copy on a route whose writer level is unknown is refused
when the profile record passes. -/
theorem zero_copy_demand_refused (ctx : ProfileContext) (a : Agreement)
    (dom : ctx.domain = .rustOnly) (demand : ctx.ports.demandsZeroCopy = true)
    (unknown : ctx.ports.writerLevel = none) :
    recordChecks ctx a 0 = some (.zeroCopyDemandRefused ctx.ports.readerLevel none) := by
  simp [recordChecks, dom, demand, unknown]

/-- Unknown direct writer is rejected at setup naming the reader integrity level. -/
theorem setup_rejects_unknown_direct_writer (ctx : ProfileContext) (a : Agreement)
    (h readerLvl svcLvl : Nat) (bilat : Bool)
    (hPath : a.path = .direct ⟨none, readerLvl, bilat, svcLvl⟩) :
    pathChecks ctx a h = some (.unknownDirectWriter readerLvl) := by
  simp [pathChecks, hPath]

/-- Unreserved copy destination is rejected at setup. -/
theorem setup_rejects_unreserved_copy (ctx : ProfileContext) (a : Agreement) (h dest cap : Nat)
    (stable : Bool) (hPath : a.path = .copy dest cap false stable) :
    pathChecks ctx a h = some .copyUnreserved := by
  simp [pathChecks, hPath]

/-- A copy destination at the null address is rejected at setup. -/
theorem setup_rejects_null_copy (ctx : ProfileContext) (a : Agreement) (h cap : Nat)
    (hPath : a.path = .copy 0 cap true true) :
    pathChecks ctx a h = some .copyNullDestination := by
  simp [pathChecks, hPath]

/-- Admission reports the exact setup issue alongside its neutral label, so a copy
capacity shortfall is never erased into a layout issue. -/
theorem precheck_preserves_setup_cause (ctx : ProfileContext) (m : Mode) (a : Agreement)
    (f : Frame) (iss : ProfileSetupIssue)
    (hSetup : setupNativeProfile ctx a (header m) = some iss) :
    precheck ctx m a f =
      some {profileReject a.route (setupRefusal iss) with setupIssue := some iss} := by
  simp [precheck, hSetup]

/-- A capacity shortfall keeps the neutral `.path` label, never `.layout`. -/
theorem capacity_label (iss : ProfileSetupIssue) (cap req : Nat)
    (h : iss.cause = .copyCapacityInsufficient cap req) :
    setupRefusal iss = .setup ⟨iss.route, iss.typeID, .path⟩ := by
  simp [setupRefusal, h]

/-! ## Counters and plain mode -/

/-- Storage/initialization failures and wrong-extent failures both route to the single
`.nativeShape` counter bin, while writer failures route to `.nativeAgreement`. -/
theorem storage_and_length_share_native_shape :
    profileCounterFor .storage = .nativeShape ∧
    profileCounterFor .length = .nativeShape ∧
    profileCounterFor .writer = .nativeAgreement :=
  ⟨rfl, rfl, rfl⟩

/-- On a Value branch at a non-null address with missing writer evidence, writer agreement
fails FIRST (`.writer` / `.nativeAgreement`), whatever the alignment. -/
theorem writer_precedes_alignment (ctx : ProfileContext) (m : Mode) (a : Agreement)
    (c : UPProtocol.Wires.Rpc.Packet) (bs : Bytes) (addr : Nat) (nz : addr ≠ 0)
    (hSel : select m a bs = some .value) :
    let rep := judge ctx m a c bs addr none
    rep.outcome = .error .writer ∧
    rep.charge = some ⟨a.route, .writer, .nativeAgreement, 1, .deferred⟩ := by
  simp [judge, nz, hSel, profileReject, profileCounterFor]

/-- Plain-mode bad length produces an explicit `.nativeShape` charge and reads nothing
-/
theorem plain_bad_length_charged (ctx : ProfileContext) (a : Agreement) (f : Frame)
    (hSetup : setupNativeProfile ctx a 0 = none) (hEnc : f.packet.encoding = a.encoding)
    (hAcc : legalAccessOK ctx a f = true) (hBadLen : f.packet.bytes.length ≠ extent a 0) :
    let r := assessCopy ctx .plain a f none (fun _ => true)
    r.1.outcome = .error .length ∧
    r.1.charge = some ⟨a.route, .length, .nativeShape, 1, .deferred⟩ ∧ r.2 = [] := by
  simp [assessCopy, assessRoute, admitted, precheck, header, hSetup, hEnc, hAcc,
    admittedLength, hBadLen, profileReject, profileCounterFor]

/-! ## Receipt preservation -/

/-- The wire stage returns exactly the neutral ingress receipt, on success and on every judged
or contended refusal. -/
theorem wire_stage_keeps_receipt (t : Replay.Table) (a : Agreement)
    (pkt : UPProtocol.Wires.Rpc.Packet) (ev : ValueEvidence) (route : String) :
    (wireStage (.ingress t) a pkt ev route).update = (Native.ingress t a pkt).update := by
  simp only [wireStage]
  split <;> rfl

/-- The evidence gate never drops a receipt. -/
theorem gate_update (route : String) (r : ProfileReport) : (gate route r).update = r.update := by
  unfold gate
  split
  · split <;> rfl
  · rfl

/-- Judging admitted ingress bytes either stops before the wire stage (no transaction, no
receipt) or returns the neutral ingress receipt on the same bytes. -/
theorem judge_ingress_receipt (ctx : ProfileContext) (t : Replay.Table) (a : Agreement)
    (c : UPProtocol.Wires.Rpc.Packet) (bs : Bytes) (addr : Nat) (w : Option Writer) :
    (judge ctx (.ingress t) a c bs addr w).update = none ∨
      (judge ctx (.ingress t) a c bs addr w).update =
        (Native.ingress t a {c with bytes := bs}).update := by
  unfold judge
  repeat' (first
    | exact .inl rfl
    | exact .inr (wire_stage_keeps_receipt _ _ _ _ _)
    | (dsimp only; split)
    | split)

/-- On both paths, a profile ingress admission either refuses before any
replay transaction or carries exactly the neutral ingress receipt for the frame's bytes, so a
late, stale, duplicate or contended refusal keeps the committed slot update. -/
theorem admitted_ingress_receipt (ctx : ProfileContext) (t : Replay.Table) (a : Agreement)
    (f : Frame) :
    (admitted ctx (.ingress t) a f).1.update = none ∨
      (admitted ctx (.ingress t) a f).1.update =
        (Native.ingress t a f.packet).update := by
  unfold admitted
  split
  · rename_i r hp
    left
    unfold precheck at hp
    split at hp
    · cases hp; rfl
    split at hp
    · cases hp; rfl
    split at hp
    · cases hp; rfl
    split at hp
    · cases hp; rfl
    · simp at hp
  · cases hpath : a.path with
    | direct tr =>
      simp only [gate_update]
      simpa using judge_ingress_receipt ctx t a f.packet f.packet.bytes f.base f.writer
    | copy dest cap res st =>
      simp only [gate_update]
      simpa using judge_ingress_receipt ctx t a {f.packet with bytes := []}
        (f.packet.bytes.map id) dest f.writer

/-! ## Reads and acquisition -/

/-- Every pre-acquisition result is a refusal. -/
theorem precheck_refuses (ctx : ProfileContext) (m : Mode) (a : Agreement) (f : Frame)
    (r : ProfileReport) (h : precheck ctx m a f = some r) : ∃ why, r.outcome = .error why := by
  unfold precheck at h
  split at h
  · cases h; exact ⟨_, rfl⟩
  split at h
  · cases h; exact ⟨_, rfl⟩
  split at h
  · cases h; exact ⟨_, rfl⟩
  split at h
  · cases h; exact ⟨_, rfl⟩
  · simp at h

/-- A pre-acquisition refusal reads no shared payload byte. -/
theorem precheck_zero_reads (ctx : ProfileContext) (m : Mode) (a : Agreement) (f : Frame)
    (r : ProfileReport) (fail : precheck ctx m a f = some r) : admitted ctx m a f = (r, []) := by
  simp [admitted, fail]

/-- A wrong encoding is refused before any copy, reading nothing. -/
theorem encoding_zero_reads (ctx : ProfileContext) (m : Mode) (a : Agreement) (f : Frame)
    (hSetup : setupNativeProfile ctx a (header m) = none)
    (bad : f.packet.encoding ≠ a.encoding) :
    (admitted ctx m a f).2 = [] ∧ (admitted ctx m a f).1.outcome = .error .encoding := by
  simp [admitted, precheck, hSetup, bad, profileReject]

/-- A known extent outside the admitted set is refused before any copy, reading nothing. -/
theorem extent_zero_reads (ctx : ProfileContext) (m : Mode) (a : Agreement) (f : Frame)
    (hSetup : setupNativeProfile ctx a (header m) = none) (hEnc : f.packet.encoding = a.encoding)
    (hAcc : legalAccessOK ctx a f = true)
    (bad : admittedLength m a f.packet.bytes.length = false) :
    (admitted ctx m a f).2 = [] ∧ (admitted ctx m a f).1.outcome = .error .length := by
  simp [admitted, precheck, hSetup, hEnc, hAcc, bad, profileReject]

/-- At most one copy pass ever reads the shared source. -/
theorem admitted_reads_at_most_one (ctx : ProfileContext) (m : Mode) (a : Agreement)
    (f : Frame) : (admitted ctx m a f).2.length ≤ 1 := by
  unfold admitted
  split
  · simp
  · split <;> simp

/-- On an admitted copy route the single pass reads the whole frame, bounded by the reserved
capacity. -/
theorem copy_single_pass (ctx : ProfileContext) (m : Mode) (a : Agreement) (f : Frame)
    (dest cap : Nat) (res st : Bool) (path : a.path = .copy dest cap res st)
    (ok : precheck ctx m a f = none) :
    (admitted ctx m a f).2 = [f.packet.bytes.length] ∧ f.packet.bytes.length ≤ cap := by
  refine ⟨by simp [admitted, ok, path], ?_⟩
  unfold precheck at ok
  split at ok
  · simp at ok
  split at ok
  · simp at ok
  split at ok
  · simp at ok
  · rename_i _ _ acc
    simp [legalAccessOK, path] at acc
    omega

/-- The direct route makes no copy. -/
theorem direct_no_copy (ctx : ProfileContext) (m : Mode) (a : Agreement) (f : Frame)
    (t : Trust) (path : a.path = .direct t) : (admitted ctx m a f).2 = [] := by
  unfold admitted
  split
  · rfl
  · simp [path]

/-- After acquisition, the copy-route verdict is a function of the private image and writer
evidence only, exactly `inspectImage` on the acquired image. -/
theorem copy_image_only (ctx : ProfileContext) (m : Mode) (a : Agreement) (f : Frame)
    (x : Acquired) (acq : acquireCopy ctx m a f = some x) :
    (admitted ctx m a f).1 = inspectImage ctx m a x f.writer := by
  unfold acquireCopy at acq
  split at acq
  · simp at acq
  · rename_i dest _ _ _ path
    split at acq
    · rename_i ok
      cases acq
      have none : precheck ctx m a f = none := Option.isNone_iff_eq_none.mp ok
      simp [admitted, none, path, inspectImage]
    · simp at acq

/-- `assessCopy` and `assessProfile` are the same transition. -/
theorem assess_copy_is_assess_profile (ctx : ProfileContext) (m : Mode) (a : Agreement)
    (f : Frame) (now : Option Nat) (op : Unit → Bool) (created ttl : Option Nat) :
    (assessCopy ctx m a f now op created ttl).1 = assessProfile ctx m a f now op created ttl :=
  rfl

/-- A failed tie reads no payload and leaves the call unchanged. -/
theorem failed_tie_zero_reads (ctx : ProfileContext) (c : UPProtocol.Wires.Rpc.Client)
    (tie : UPProtocol.Wires.Rpc.Tenure) (a : Agreement) (f : Frame) (now : Option Nat)
    (op : Unit → Bool) (created ttl : Option Nat)
    (bad : UPProtocol.Wires.Rpc.correlate c tie = none) :
    let r := assessCopy ctx (.reply c tie) a f now op created ttl
    r.2 = [] ∧ r.1.outcome = .error .tie ∧ r.1.client = some {call := c} := by
  simp [assessCopy, assessRoute, bad, profileReject]

/-! ## Validated images -/

/-- An image view exists only for an image that validated to a Value shape. -/
theorem validate_image_checked (ctx : ProfileContext) (m : Mode) (a : Agreement) (x : Acquired)
    (w : Option Writer) (v : ImageView ctx m a) (ok : validateImage ctx m a x w = some v) :
    (inspectImage ctx m a x w).outcome = .ok v.shape ∧ v.shape.value = true := by
  unfold validateImage at ok
  split at ok
  · simp at ok
  · rename_i shape h
    split at ok
    · cases ok; exact ⟨h, by assumption⟩
    · simp at ok

/-- A refused image (for example a corrupted CRC) yields no view and hence no typed read. -/
theorem refused_image_no_view (ctx : ProfileContext) (m : Mode) (a : Agreement) (x : Acquired)
    (w : Option Writer) (why : Refusal) (bad : (inspectImage ctx m a x w).outcome = .error why) :
    validateImage ctx m a x w = none := by
  unfold validateImage
  split
  · rfl
  · rename_i h; rw [bad] at h; cases h

/-- A typed read requires the private image to be held by its current owner. -/
theorem released_image_unreadable {ctx : ProfileContext} {m : Mode} {a : Agreement}
    (v : ImageView ctx m a) (o : UPProtocol.Wires.Rpc.Owner) (dead : o ≠ .held)
    (name : List String) (i : Nat) : readImage v o name i = none := by
  simp [readImage, dead, guard]

/-! ## Non-null storage -/

/-- Legal access implies a non-null source allocation inside the platform address space. -/
theorem legal_access_non_null (ctx : ProfileContext) (a : Agreement) (f : Frame)
    (ok : legalAccessOK ctx a f = true) :
    f.base ≠ 0 ∧ f.base + f.capacity ≤ ctx.addressLimit := by
  unfold legalAccessOK at ok
  split at ok <;> simp at ok <;> omega

/-- A pre-acquisition pass implies legal, non-null access. -/
theorem precheck_access (ctx : ProfileContext) (m : Mode) (a : Agreement) (f : Frame)
    (ok : precheck ctx m a f = none) : legalAccessOK ctx a f = true := by
  unfold precheck at ok
  split at ok
  · simp at ok
  split at ok
  · simp at ok
  split at ok
  · simp at ok
  · rename_i _ _ acc
    simpa using acc

/-- An admitted frame (any accepted outcome on either path) never sits at the null
address, even with a zero-byte value. -/
theorem admitted_base_non_null (ctx : ProfileContext) (m : Mode) (a : Agreement) (f : Frame)
    (s : Shape) (ok : (admitted ctx m a f).1.outcome = .ok s) : f.base ≠ 0 := by
  unfold admitted at ok
  split at ok
  · rename_i r hp
    exfalso
    unfold precheck at hp
    split at hp
    · cases hp; simp [profileReject] at ok
    split at hp
    · cases hp; simp [profileReject] at ok
    split at hp
    · cases hp; simp [profileReject] at ok
    split at hp
    · cases hp; simp [profileReject] at ok
    · simp at hp
  · rename_i hp
    exact (legal_access_non_null ctx a f (precheck_access ctx m a f hp)).1

/-- Judging at the null address is refused before any field access. -/
theorem judge_null_refused (ctx : ProfileContext) (m : Mode) (a : Agreement)
    (c : UPProtocol.Wires.Rpc.Packet) (bs : Bytes) (w : Option Writer) :
    (judge ctx m a c bs 0 w).outcome = .error .storage := by
  simp [judge, profileReject]

/-! ## Value evidence -/

/-- Evidence is complete exactly when each of the six checks passed. -/
theorem complete_iff (ev : ValueEvidence) :
    ev.complete = true ↔ ev.accessChecked = true ∧ ev.addressChecked = true ∧
      ev.extentChecked = true ∧ ev.writerChecked = true ∧ ev.alignmentChecked = true ∧
      ev.pathChecked = true := by
  simp [ValueEvidence.complete, and_assoc]

/-- The gate accepts a Value only with complete evidence. -/
theorem gate_value_complete (route : String) (r : ProfileReport) (s : Shape)
    (ok : (gate route r).outcome = .ok s) (val : s.value = true) :
    (gate route r).evidence.complete = true := by
  unfold gate at ok ⊢
  split at ok
  · rename_i shape hs
    split at ok
    · simp [profileReject] at ok
    · rename_i keep
      rw [hs] at ok; cases ok
      simp [keep]
      simp [val] at keep
      exact keep
  · rename_i hs; rw [hs] at ok; cases ok

/-- Admission on either path never yields a Value without complete evidence. -/
theorem admitted_value_complete (ctx : ProfileContext) (m : Mode) (a : Agreement) (f : Frame)
    (s : Shape) (ok : (admitted ctx m a f).1.outcome = .ok s) (val : s.value = true) :
    (admitted ctx m a f).1.evidence.complete = true := by
  cases hp : precheck ctx m a f with
  | some r =>
    obtain ⟨why, hw⟩ := precheck_refuses ctx m a f r hp
    simp [admitted, hp, hw] at ok
  | none =>
    simp only [admitted, hp] at ok ⊢
    cases hpath : a.path <;> simp only [hpath] at ok ⊢ <;> exact gate_value_complete _ _ s ok val

/-- If a Value shape lacks ANY required check (even at equal extents `P = E = 48`),
`publishProfileValue` emits one `.nativeShape` refusal and NO view; a still-open call has its
claim released and the shape refusal recorded as its last refusal, leaving any advisory to take
precedence at expiry. -/
theorem unchecked_value_refused_and_recorded (route : String)
    (c : UPProtocol.Wires.Rpc.Client) (r : ProfileReport) (s : Shape)
    (hOk : r.outcome = .ok s) (hVal : s.value = true) (hMiss : r.evidence.complete = false)
    (live : c.openCall = true) :
    publishProfileValue route (some c) r =
      (.error ⟨route, .storage, .nativeShape, 1, .deferred⟩,
        some {c with claimed := false, last := some .storage}) := by
  simp [publishProfileValue, hOk, hVal, hMiss, live, callCause]

/-- The refusal recorded for an incomplete Value keeps advisory precedence. -/
theorem unchecked_value_keeps_advisory (route : String)
    (c : UPProtocol.Wires.Rpc.Client) (r : ProfileReport) (s : Shape) (k : Nat)
    (hOk : r.outcome = .ok s) (hVal : s.value = true) (hMiss : r.evidence.complete = false)
    (live : c.openCall = true) (adv : c.advisory = some k) :
    ((publishProfileValue route (some c) r).2.map UPProtocol.Wires.Rpc.timeoutName) =
      some (.advisory k) := by
  simp [publishProfileValue, hOk, hVal, hMiss, live, UPProtocol.Wires.Rpc.timeoutName, adv]

/-! ## Clocks on the reply path -/

/-- A failed call-clock read carries no frame charge. -/
theorem clock_failure_uncharged (route : String) :
    (lateReport route .clockFailed).charge = none := by
  simp [lateReport]

/-- A missed operation bound is a frame-only refusal under its own name. -/
theorem operation_miss_named (route : String) :
    (lateReport route .operationExpired).outcome = .error .operation := by
  simp [lateReport, lateRefusal, profileReject]

/-- A frame-only refusal recorded at `t ≤ D` keeps the call pending through arbitration. -/
theorem frame_only_keeps_call {c : UPProtocol.Wires.Rpc.Client}
    (token : UPProtocol.Wires.Rpc.Claim c) (why : Refusal) (t : Nat) (timely : t ≤ c.deadline)
    (keeps : (callCause why).endsCall = false) :
    (arbitrateStep (α := Shape) c (some t) (.arrival token (.error (callCause why)))).call.openCall
      = true := by
  have late : ¬ c.deadline < t := Nat.not_lt.mpr timely
  generalize callCause why = cause at keeps ⊢
  cases cause <;> simp [UPProtocol.Wires.Rpc.Failure.endsCall] at keeps <;>
    simp [arbitrateStep, UPProtocol.Wires.Rpc.step, UPProtocol.Wires.Rpc.refuse,
      UPProtocol.Wires.Rpc.claimed, token.pending, late]

/-! ## Custody -/

/-- A revoked key stays revoked across every legal custody step, so a stale handle
reinstalled at the same key is never readable again. -/
theorem custody_revocation_persists (h h' : ProfileCustodyHistory) (k : Key)
    (r : Revoked h.leases k) (reach : CustodyReachable h h') : Revoked h'.leases k := by
  induction reach with
  | refl => exact r
  | step _ st ih =>
    cases st with
    | install l => exact install_keeps_revoked _ l k ih
    | release k' imm => exact release_keeps_revoked _ k' k imm ih
    | charge => exact ih

/-- After release, every later custody history refuses reads through that key. -/
theorem custody_release_revokes_reads {m : Mode} {a : Agreement} {f : Frame}
    (h h' : ProfileCustodyHistory) (k : Key) (imm : Bool) (occupied : (h.leases k).isSome)
    (reach : CustodyReachable {h with leases := releaseInStore h.leases k imm} h')
    (v : View m a f) (name : List String) (i : Nat) :
    readInStore h'.leases v k name i = none :=
  revoked_unreadable _ v k name i
    (custody_revocation_persists _ _ k (release_revokes h.leases k imm occupied) reach)

/-- Posting a refused frame identity twice through the profile transition debits once
-/
theorem profile_charge_at_most_once (hist : ProfileCustodyHistory) (frameId : Nat)
    (p : Plan) (c : ProfileCharge) :
    (hist.post frameId p c).post frameId p c = hist.post frameId p c := by
  have := UPProtocol.Wires.Rpc.post_once_idempotent hist.charges frameId p
    (UPProtocol.Wires.Rpc.debit p.key (callCause c.cause)) rfl
  simp only at this
  simp [ProfileCustodyHistory.post, this]

/--  (`req~ssr-integrity-composition-value-branch-checks~2`,
`req~ssr-integrity-composition-outer-address-checked~2`,
`req~ssr-integrity-composition-outer-address-refused~1`): on the value branch, when writer
layout and ABI checks pass, a misaligned outer payload address (`address % alignment ≠ 0`) is
refused as `.storage` with profile counter `.nativeShape` and `addressChecked = false`. -/
theorem value_branch_misaligned_outer_refused (ctx : ProfileContext) (m : Mode) (a : Agreement)
    (control : UPProtocol.Wires.Rpc.Packet) (bytes : Bytes) (address : Nat)
    (writer : Option Writer) (hNonNull : address ≠ 0)
    (hVal : select m a bytes = some .value)
    (hWriter : writer.any (matchesWriter a) = true)
    (hMisalign : address % a.expected.alignment ≠ 0) :
    let rep := judge ctx m a control bytes address writer
    rep.outcome = .error .storage ∧
    rep.charge = some ⟨a.route, .storage, .nativeShape, 1, .deferred⟩ ∧
    rep.evidence.addressChecked = false := by
  simp [judge, hNonNull, hVal, hWriter, hMisalign, profileReject, profileCounterFor]

/--  (`req~ssr-integrity-composition-value-branch-checks~2`): check 4 (writer layout/ABI,
outer address alignment, and checked numeric inner address) runs on the value branch ONLY; a
non-value branch proceeds directly to `wireStage` regardless of writer or outer alignment. -/
theorem non_value_branch_skips_check4 (ctx : ProfileContext) (m : Mode) (a : Agreement)
    (control : UPProtocol.Wires.Rpc.Packet) (bytes : Bytes) (address : Nat)
    (writer : Option Writer) (br : Branch) (hNonNull : address ≠ 0)
    (hBr : select m a bytes = some br) (hNotVal : br ≠ .value) :
    judge ctx m a control bytes address writer =
      wireStage m a { control with bytes }
        { accessChecked := true, pathChecked := true, addressChecked := true,
          extentChecked := true } a.route := by
  simp [judge, hNonNull, hBr, hNotVal]

end UPProtocol.Profile.Wires.Native
