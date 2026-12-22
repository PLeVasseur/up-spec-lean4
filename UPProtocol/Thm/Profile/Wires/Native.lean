import UPProtocol.Spec.Profile.Wires.Native
import UPProtocol.Thm.Profile.Wires.Rpc
import UPProtocol.Thm.Wires.Lease
import UPProtocol.Thm.Wires.Native

/-!
# Profile native integrity setup, one admission transition, value evidence and custody proofs

Proves:
* setup refusals by exact cause, preserved through admission; the effective writer level is the
  minimum over the service and every capable writer, unknown when any is unknown, and every
  passing direct path has a known effective level at or above the reader's.
* the deployment's native agreement is authoritative: the built-in identifier is not exempt and
  a contradicting auxiliary record is refused.
* writer before alignment, unified counter bins, plain-mode charges, encoding exits.
* the replay receipt of the neutral ingress is preserved on every judged or contended outcome,
  on both paths.
* zero shared payload reads before admission, one bounded copy at most, one extent comparison
  whose classification agrees with the neutral selector (`extent_select_agrees`), a definite
  Value's acquired writer checked before copying, peer agreement on the private Value path,
  and `assessCopy` is the same transition as `assessProfile`.
* typed reads only through a validated image view, which exists only when the same full
  transition record admitted the frame, made its copy pass and accepted it as a Value under the
  recorded writer; nothing is judged a second time.
* an accepted RPC completion is classified from the verified row only.
* frame-only time refusals keep the call pending; a failed clock read is never charged, also
  through publication; a nonmember never consults the time gate.
* admitted storage is non-null and representable.
* no Value is accepted without complete evidence; an incomplete Value is refused,
  charged once and recorded on the open call.
* profile custody keeps revocation persistent, posts the authoritative bin exactly, preserves
  every other bin and debits each frame once.

## Main theorems

* `setup_core_cause`, `setup_record_cause`, `effective_writer_le`, `direct_path_effective`
* `builtin_not_exempt`, `agreed_conflict_refused`
* `admitted_ingress_receipt`, `wire_stage_keeps_receipt`
* `precheck_zero_reads`, `admitted_reads_at_most_one`, `copy_single_pass`, `admit_image`
* `precheck_value_writer`, `precheck_value_writer_refused`, `receive_copy_trace_exact`,
  `admit_copy_probes`, `admit_header_no_writer_probe`, `admit_tie_identity_refused`
* `unstable_copy_refused`, `assess_reads_checked`, `transition_from_admit`,
  `view_from_accepted_transition`
* `replacement_writer_no_view`, `writerless_no_view`, `completion_from_verified`
* `assess_copy_is_assess_profile`, `validate_image_checked`, `admitted_base_non_null`
* `admitted_value_complete` (premises: an accepted outcome `.ok s` of `admitted` on either path
  with `s.value = true`; conclusion: the reported `ValueEvidence` is complete, so access, address,
  extent, writer, alignment and path were each checked),
  `unchecked_value_refused_and_recorded`, `publish_error_no_charge`
* `reply_nonmember_skips_time`, `custody_revocation_persists`, `post_counts_exact`,
  `profile_charge_at_most_once`.
-/

namespace UPProtocol.Profile.Wires.Native

open UPProtocol.Wires
open UPProtocol.Wires.E2E
open UPProtocol.Wires.Native
open UPProtocol.Profile.Wires.Rpc

/-! ## Effective writer level -/

/-- `minKnown` is known only when both arguments are known. -/
theorem minKnown_some {x y : Option Nat} {w : Nat} (h : minKnown x y = some w) :
    ∃ a b, x = some a ∧ y = some b ∧ w = min a b := by
  cases x <;> cases y <;> simp [minKnown] at h ⊢
  omega

/-- Folding from an unknown level stays unknown. -/
theorem foldl_minKnown_none (l : List (Option Nat)) : l.foldl minKnown none = none := by
  induction l with
  | nil => rfl
  | cons w ws ih => simpa [List.foldl, minKnown] using ih

/-- A known fold result is at most the initial level and at most every folded level, all of
which are known. -/
theorem foldl_minKnown_le (l : List (Option Nat)) (init : Option Nat) (e : Nat)
    (h : l.foldl minKnown init = some e) :
    (∃ i, init = some i ∧ e ≤ i) ∧ ∀ w ∈ l, ∃ x, w = some x ∧ e ≤ x := by
  induction l generalizing init with
  | nil => simp at h; exact ⟨⟨e, h, Nat.le_refl _⟩, by simp⟩
  | cons w ws ih =>
    simp only [List.foldl] at h
    obtain ⟨⟨i, hi, hle⟩, rest⟩ := ih _ h
    obtain ⟨a, b, ha, hb, hm⟩ := minKnown_some hi
    refine ⟨⟨a, ha, by omega⟩, ?_⟩
    intro v hv
    simp only [List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact ⟨b, hb, by omega⟩
    · exact rest v hv

/-- The effective writer level is at most the service's recorded level and at most every capable
writer's level, all of which are known. -/
theorem effective_writer_le (ctx : ProfileContext) (e : Nat)
    (h : effectiveWriter ctx = some e) :
    ctx.serviceLevelKnown = true ∧ e ≤ ctx.ports.serviceLevel ∧
      ∀ w ∈ capableWriters ctx, ∃ x, w = some x ∧ e ≤ x := by
  unfold effectiveWriter at h
  obtain ⟨⟨i, hi, hle⟩, rest⟩ := foldl_minKnown_le _ _ e h
  by_cases hk : ctx.serviceLevelKnown = true
  · simp [hk] at hi
    exact ⟨hk, hi ▸ hle, rest⟩
  · simp [hk] at hi

/-- An unknown publishing writer makes the effective writer level unknown. -/
theorem effective_unknown_writer (ctx : ProfileContext) (h : ctx.ports.writerLevel = none) :
    effectiveWriter ctx = none := by
  unfold effectiveWriter capableWriters
  rw [h]
  cases ctx.serviceLevelKnown <;> simp [List.foldl, minKnown, foldl_minKnown_none]

/-- An unknown service level makes the effective writer level unknown. -/
theorem effective_unknown_service (ctx : ProfileContext) (h : ctx.serviceLevelKnown = false) :
    effectiveWriter ctx = none := by
  simp [effectiveWriter, h, foldl_minKnown_none]

/-- Every passing direct path has a known effective writer level at or above the reader's
level, whatever the trust record states (`req~ssr-integrity-zero-copy~1`,
`req~ssr-integrity-zero-copy-known-writer~1`). -/
theorem direct_path_effective (ctx : ProfileContext) (a : Agreement) (h : Nat) (t : Trust)
    (hPath : a.path = .direct t) (ok : pathChecks ctx a h = none) :
    ∃ e, effectiveWriter ctx = some e ∧ ctx.ports.readerLevel ≤ e := by
  unfold pathChecks at ok
  rw [hPath] at ok
  simp only at ok
  split at ok
  · simp at ok
  · rename_i w hw
    obtain ⟨a1, b1, h1, _, hw1⟩ := minKnown_some hw
    obtain ⟨e, b2, he, _, ha1⟩ := minKnown_some h1
    refine ⟨e, he, ?_⟩
    split at ok
    · simp at ok
    · omega

/-! ## Setup -/

/-- A non-path neutral setup failure is reported with its own neutral cause. -/
theorem setup_core_cause (ctx : ProfileContext) (a : Agreement) (h : Nat) (iss : SetupIssue)
    (hCore : Native.setup a h = some iss) (other : iss.cause ≠ .path) :
    setupNativeProfile ctx a h = some ⟨a.route, a.expected.typeID, .core iss⟩ := by
  simp [setupNativeProfile, hCore, other]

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

/-- The built-in identifier is not exempt from deployment agreement: a protected route stating
`0xF0E2` in a deployment that agreed it for nothing is refused as unagreed. -/
theorem builtin_not_exempt (ctx : ProfileContext) (a : Agreement) (h : Nat)
    (prot : h ≠ 0) (dom : ctx.domain = .rustOnly) (name : ctx.record.profile = profileName)
    (builtin : ctx.record.identifier = builtinIdentifier)
    (unagreed : deploymentAgrees a builtinIdentifier = false) :
    recordChecks ctx a h = some (.identifierUnagreed builtinIdentifier) := by
  have r : 0xf000 ≤ builtinIdentifier ∧ builtinIdentifier ≤ 0xfffe := by decide
  simp only [recordChecks, dom, name, builtin, unagreed]
  simp [r, prot]

/-- An auxiliary agreed identifier contradicting `deployment.native` is refused, never
silently ignored. -/
theorem agreed_conflict_refused (ctx : ProfileContext) (a : Agreement) (h : Nat)
    (prot : h ≠ 0) (dom : ctx.domain = .rustOnly) (name : ctx.record.profile = profileName)
    (range : 0xf000 ≤ ctx.record.identifier ∧ ctx.record.identifier ≤ 0xfffe)
    (agrees : deploymentAgrees a ctx.record.identifier = true) (x : Nat)
    (aux : ctx.record.agreed = some x) (conflict : a.deployment.native ≠ some x) :
    recordChecks ctx a h = some (.agreedConflict ctx.record.identifier (some x)) := by
  simp [recordChecks, dom, prot, name, range, agrees, aux, conflict]

/-- A reader demanding zero-copy on a route whose publishing writer level is unknown is
refused when the profile record and declared levels pass. -/
theorem zero_copy_demand_refused (ctx : ProfileContext) (a : Agreement)
    (dom : ctx.domain = .rustOnly) (demand : ctx.ports.demandsZeroCopy = true)
    (unknown : ctx.ports.writerLevel = none) (levels : undeclaredLevel ctx = none) :
    recordChecks ctx a 0 = some (.zeroCopyDemandRefused ctx.ports.readerLevel none) := by
  simp [recordChecks, dom, demand, levels, effective_unknown_writer ctx unknown]

/-- An unknown effective direct writer is rejected at setup naming the reader integrity level. -/
theorem setup_rejects_unknown_direct_writer (ctx : ProfileContext) (a : Agreement)
    (h readerLvl svcLvl : Nat) (bilat : Bool)
    (hPath : a.path = .direct ⟨none, readerLvl, bilat, svcLvl⟩) :
    pathChecks ctx a h =
      some (.unknownDirectWriter (max ctx.ports.readerLevel readerLvl)) := by
  simp only [pathChecks, hPath]
  cases effectiveWriter ctx <;> simp [minKnown]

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
theorem precheck_preserves_setup_cause (ctx : ProfileContext) (m : ProfileMode) (a : Agreement)
    (f : Frame) (iss : ProfileSetupIssue)
    (hSetup : setupNativeProfile ctx a (header m.core) = some iss) :
    precheck ctx m a f =
      .error {profileReject a.route (setupRefusal iss) with setupIssue := some iss} := by
  simp [precheck, hSetup]

/-- A capacity shortfall keeps the neutral `.path` label, never `.layout`. -/
theorem capacity_label (iss : ProfileSetupIssue) (cap req : Nat)
    (h : iss.cause = .copyCapacityInsufficient cap req) :
    setupRefusal iss = .setup ⟨iss.route, iss.typeID, .path⟩ := by
  simp [setupRefusal, h]

/-! ## Counters, encoding exits and plain mode -/

/-- Storage/initialization failures and wrong-extent failures both route to the single
`.nativeShape` counter bin, while writer failures route to `.nativeAgreement`. -/
theorem storage_and_length_share_native_shape :
    profileCounterFor .storage = .nativeShape ∧
    profileCounterFor .length = .nativeShape ∧
    profileCounterFor .writer = .nativeAgreement :=
  ⟨rfl, rfl, rfl⟩

/-- On a Value branch with missing writer evidence, writer agreement fails FIRST
(`.writer` / `.nativeAgreement`), whatever the address or alignment. -/
theorem writer_precedes_alignment (ctx : ProfileContext) (m : ProfileMode) (a : Agreement)
    (x : AdmittedExtent) (c : UPProtocol.Wires.Rpc.Packet) (bs : Bytes) (addr : Nat)
    (hSel : x.branch bs = .value) :
    let rep := judge ctx m a x c bs addr none
    rep.outcome = .error .writer ∧
    rep.charge = some ⟨a.route, .writer, .nativeAgreement, 1, .deferred⟩ := by
  simp [judge, hSel, profileReject, profileCounterFor]

/-- Plain-mode bad length produces an explicit `.nativeShape` charge and reads nothing, after
exactly one identifier comparison and one extent comparison. -/
theorem plain_bad_length_charged (ctx : ProfileContext) (a : Agreement) (f : Frame)
    (hSetup : setupNativeProfile ctx a 0 = none) (hPres : f.packet.present = true)
    (hEnc : f.packet.encoding = a.encoding)
    (hAcc : legalAccessOK ctx a f = true) (hBadLen : f.packet.bytes.length ≠ extent a 0) :
    let r := assessCopy ctx .plain a f none (fun _ => true)
    r.1.outcome = .error .length ∧
    r.1.charge = some ⟨a.route, .length, .nativeShape, 1, .deferred⟩ ∧ r.2 = [] ∧
    r.1.probes = { encodingComparisons := 1, extentComparisons := 1 } := by
  simp [assessCopy, assessRoute, transition, admitFrame, precheck, admissionExit,
    ProfileMode.core, header, hSetup,
    hEnc, hAcc, hPres, encodingExit, admittedExtent, hBadLen, profileReject, profileCounterFor]

/-- Exit 4: an absent payload on the unprotected route leaves before any identifier
comparison, refused once as a missing payload, with no copy. -/
theorem plain_absent_payload_exit (ctx : ProfileContext) (a : Agreement) (f : Frame)
    (hSetup : setupNativeProfile ctx a 0 = none) (absent : f.packet.present = false) :
    let r := assessCopy ctx .plain a f none (fun _ => true)
    r.1.outcome = .error .missingPayload ∧ r.2 = [] ∧ r.1.probes.encodingComparisons = 0 := by
  simp [assessCopy, assessRoute, transition, admitFrame, precheck, admissionExit,
    ProfileMode.core, header, hSetup,
    absent, encodingExit, profileReject]

/-- Exit 6: an undeclared identifier on the unprotected route is compared once and refused
under the mismatch cause, with no extent comparison and no copy. -/
theorem plain_mismatch_exit (ctx : ProfileContext) (a : Agreement) (f : Frame)
    (hSetup : setupNativeProfile ctx a 0 = none) (hPres : f.packet.present = true)
    (bad : f.packet.encoding ≠ a.encoding) :
    let r := assessCopy ctx .plain a f none (fun _ => true)
    r.1.outcome = .error .encoding ∧ r.2 = [] ∧
      r.1.probes = { encodingComparisons := 1 } := by
  simp [assessCopy, assessRoute, transition, admitFrame, precheck, admissionExit,
    ProfileMode.core, header, hSetup,
    hPres, bad, encodingExit, profileReject]

/-- A protected route carries the protection gate's identifier verdict: admission makes no
second identifier comparison, and compares the extent exactly once. -/
theorem protected_verdict_carried (m : ProfileMode) (prot : header m.core ≠ 0) :
    (admissionProbes m).encodingComparisons = 0 ∧ (admissionProbes m).extentComparisons = 1 := by
  simp [admissionProbes, prot]

/-- Exit 2: on a protected ingress route another identifier or an absent payload is refused as
unprotected traffic by the protection gate, before any copy. -/
theorem protected_other_identifier_unprotected (ctx : ProfileContext) (t : RustTable)
    (a : Agreement) (f : Frame) (now : Option Nat) (op : Unit → Bool)
    (created ttl : Option Nat) (copy : CopyObservation)
    (mem : member t.table.plan f.packet.sender = true) (timely : op () = true)
    (other : encodingExit a f.packet ≠ .matched) :
    let r := assessRoute ctx (.ingress t) a f now op created ttl copy
    r.1.outcome = .error .unprotected ∧ r.2 = [] := by
  simp [assessRoute, transition, UPProtocol.Wires.Rpc.screen, mem, timely, other, profileReject]

/-! ## Receipt preservation -/

/-- The wire stage keeps its evidence argument on every outcome. -/
theorem wire_stage_evidence (m : ProfileMode) (a : Agreement) (pkt : UPProtocol.Wires.Rpc.Packet)
    (ev : ValueEvidence) (route : String) : (wireStage m a pkt ev route).evidence = ev := by
  unfold wireStage
  split
  · rfl
  all_goals (dsimp only; split <;> rfl)

/-- The wire stage returns exactly the neutral ingress receipt, on success and on every judged
or contended refusal. -/
theorem wire_stage_keeps_receipt (t : RustTable) (a : Agreement)
    (pkt : UPProtocol.Wires.Rpc.Packet) (ev : ValueEvidence) (route : String) :
    (wireStage (.ingress t) a pkt ev route).update = (Native.ingress t.table a pkt).update := by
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
theorem judge_ingress_receipt (ctx : ProfileContext) (t : RustTable) (a : Agreement)
    (x : AdmittedExtent) (c : UPProtocol.Wires.Rpc.Packet) (bs : Bytes) (addr : Nat)
    (w : Option Writer) (carried : Bool := false) :
    (judge ctx (.ingress t) a x c bs addr w carried).update = none ∨
      (judge ctx (.ingress t) a x c bs addr w carried).update =
        (Native.ingress t.table a {c with bytes := bs}).update := by
  unfold judge
  repeat' (first
    | exact .inl rfl
    | exact .inr (wire_stage_keeps_receipt _ _ _ _ _)
    | (dsimp only; split)
    | split)

/-- The copy-route body either refuses at check 1 (no receipt) or keeps the judgement's
receipt. -/
theorem admit_copy_ingress_receipt (ctx : ProfileContext) (t : RustTable) (a : Agreement)
    (x : AdmittedExtent) (c : UPProtocol.Wires.Rpc.Packet) (bs : Bytes) (dest : Nat)
    (w : Option Writer) (copy : CopyObservation) (n : Nat) (carried : Bool := false) :
    (admitCopy ctx (.ingress t) a x c bs dest w copy n carried).update = none ∨
      (admitCopy ctx (.ingress t) a x c bs dest w copy n carried).update =
        (Native.ingress t.table a {c with bytes := bs}).update := by
  unfold admitCopy
  split
  · exact .inl rfl
  · rw [gate_update]; exact judge_ingress_receipt ctx t a x c bs dest w carried

/-- Every pre-acquisition refusal carries no replay receipt. -/
theorem precheck_no_receipt (ctx : ProfileContext) (m : ProfileMode) (a : Agreement) (f : Frame)
    (r : ProfileReport) (h : precheck ctx m a f = .error r) : r.update = none := by
  unfold precheck at h
  repeat' split at h
  all_goals (cases h; try rfl)

/-- On both paths, a profile ingress admission either refuses before any replay transaction or
carries exactly the neutral ingress receipt for the frame's bytes, so a late, stale, duplicate
or contended refusal keeps the committed slot update. -/
theorem admitted_ingress_receipt (ctx : ProfileContext) (t : RustTable) (a : Agreement)
    (f : Frame) (copy : CopyObservation) :
    (admitted ctx (.ingress t) a f copy).1.update = none ∨
      (admitted ctx (.ingress t) a f copy).1.update =
        (Native.ingress t.table a f.packet).update := by
  unfold admitted admitFrame
  split
  · rename_i r hp
    exact .inl (precheck_no_receipt ctx _ a f r hp)
  · rename_i x _
    cases hpath : a.path with
    | direct tr =>
      simp only [gate_update]
      simpa using judge_ingress_receipt ctx t a x f.packet f.packet.bytes f.base f.writer
        (x == .value)
    | copy dest cap res st =>
      simpa using admit_copy_ingress_receipt ctx t a x {f.packet with bytes := []}
        f.packet.bytes dest f.writer copy f.packet.bytes.length (x == .value)

/-! ## Reads, extent classification and acquisition -/

/-- Every pre-acquisition result is a refusal. -/
theorem precheck_refuses (ctx : ProfileContext) (m : ProfileMode) (a : Agreement) (f : Frame)
    (r : ProfileReport) (h : precheck ctx m a f = .error r) : ∃ why, r.outcome = .error why := by
  unfold precheck at h
  repeat' split at h
  all_goals (cases h; try exact ⟨_, rfl⟩)

/-- A pre-acquisition pass carries the classification of the one extent comparison. -/
theorem precheck_extent (ctx : ProfileContext) (m : ProfileMode) (a : Agreement) (f : Frame)
    (x : AdmittedExtent) (ok : precheck ctx m a f = .ok x) :
    admittedExtent m.core a f.packet.bytes.length = some x := by
  unfold precheck at ok
  repeat' split at ok
  all_goals (cases ok; try assumption)

/-- A pre-acquisition pass implies legal, non-null access. -/
theorem precheck_access (ctx : ProfileContext) (m : ProfileMode) (a : Agreement) (f : Frame)
    (x : AdmittedExtent) (ok : precheck ctx m a f = .ok x) : legalAccessOK ctx a f = true := by
  unfold precheck at ok
  repeat' split at ok
  all_goals (cases ok; try simp_all)

/-- `req~wire-native-copy-route-identity-validation-before-exposure~3`: a carried definite-Value
classification certifies that the writer layout, ABI and generation comparison already passed on
acquired metadata, before any copy. -/
theorem precheck_value_writer (ctx : ProfileContext) (m : ProfileMode) (a : Agreement) (f : Frame)
    (ok : precheck ctx m a f = .ok .value) : f.writer.any (matchesWriter a) = true := by
  unfold precheck at ok
  repeat' split at ok
  all_goals (cases ok; try simp_all)

/-- PRECHECK B07: a definite Value with refused writer identity is refused by the
pre-acquisition admission itself, with one writer comparison and no check-1 or copy probes. -/
theorem precheck_value_writer_refused (ctx : ProfileContext) (m : ProfileMode) (a : Agreement)
    (f : Frame) (hSetup : setupNativeProfile ctx a (header m.core) = none)
    (hExit : admissionExit m a f.packet = .matched) (hAcc : legalAccessOK ctx a f = true)
    (hX : admittedExtent m.core a f.packet.bytes.length = some .value)
    (hW : f.writer.any (matchesWriter a) = false) :
    ∃ r, precheck ctx m a f = .error r ∧ r.outcome = .error .writer ∧
      r.charge = some ⟨a.route, .writer, .nativeAgreement, 1, .deferred⟩ ∧
      r.probes.writerComparisons = 1 ∧ r.probes.privateAccessChecks = 0 ∧
      r.probes.valuePayloadCopies = 0 := by
  simp [precheck, hSetup, hExit, hAcc, hX, hW, profileReject, profileCounterFor]

/-- A pre-acquisition refusal reads no shared payload byte. -/
theorem precheck_zero_reads (ctx : ProfileContext) (m : ProfileMode) (a : Agreement) (f : Frame)
    (copy : CopyObservation) (r : ProfileReport) (fail : precheck ctx m a f = .error r) :
    admitted ctx m a f copy = (r, []) ∧ (admitFrame ctx m a f copy).image = none := by
  simp [admitted, admitFrame, fail]

/-- A known extent outside the admitted set is refused before any copy, reading nothing. -/
theorem extent_zero_reads (ctx : ProfileContext) (m : ProfileMode) (a : Agreement) (f : Frame)
    (copy : CopyObservation) (hSetup : setupNativeProfile ctx a (header m.core) = none)
    (hExit : header m.core = 0 → encodingExit a f.packet = .matched)
    (hAcc : legalAccessOK ctx a f = true)
    (bad : admittedExtent m.core a f.packet.bytes.length = none) :
    (admitted ctx m a f copy).2 = [] ∧ (admitted ctx m a f copy).1.outcome = .error .length := by
  have he := hExit
  simp only [admitted, admitFrame, precheck, hSetup]
  by_cases h0 : header m.core = 0
  · simp [admissionExit, h0, he h0, hAcc, bad, profileReject]
  · simp [admissionExit, h0, hAcc, bad, profileReject]

/-- At most one copy pass ever reads the shared source. -/
theorem admitted_reads_at_most_one (ctx : ProfileContext) (m : ProfileMode) (a : Agreement)
    (f : Frame) (copy : CopyObservation) : (admitted ctx m a f copy).2.length ≤ 1 := by
  unfold admitted admitFrame
  split
  · simp
  · split <;> simp

/-- On an admitted copy route the single pass reads the whole frame, bounded by the reserved
capacity, and its image is exactly the source's admitted bytes. -/
theorem copy_single_pass (ctx : ProfileContext) (m : ProfileMode) (a : Agreement) (f : Frame)
    (copy : CopyObservation) (dest cap : Nat) (res st : Bool)
    (path : a.path = .copy dest cap res st) (x : AdmittedExtent)
    (ok : precheck ctx m a f = .ok x) :
    (admitted ctx m a f copy).2 = [f.packet.bytes.length] ∧ f.packet.bytes.length ≤ cap ∧
      (admitFrame ctx m a f copy).image = some ⟨{ f.packet with bytes := [] }, f.packet.bytes, dest,
        f.packet.bytes.length, x, f.writer, x == .value, f.base, f.generation, copy⟩ := by
  refine ⟨by simp [admitted, admitFrame, ok, path], ?_, by simp [admitFrame, ok, path]⟩
  have acc := precheck_access ctx m a f x ok
  simp [legalAccessOK, path] at acc
  omega

/-- The direct route makes no copy and has no image. -/
theorem direct_no_copy (ctx : ProfileContext) (m : ProfileMode) (a : Agreement) (f : Frame)
    (copy : CopyObservation) (t : Trust) (path : a.path = .direct t) :
    (admitted ctx m a f copy).2 = [] ∧ (admitFrame ctx m a f copy).image = none := by
  unfold admitted admitFrame
  split
  · exact ⟨rfl, rfl⟩
  · simp [path]

/-- A copy pass happens only after a pre-acquisition pass on a copy path. -/
theorem admitted_reads_ne_nil (ctx : ProfileContext) (m : ProfileMode) (a : Agreement) (f : Frame)
    (copy : CopyObservation) (h : (admitted ctx m a f copy).2 ≠ []) :
    ∃ x, precheck ctx m a f = .ok x ∧ ∃ dest cap res st, a.path = .copy dest cap res st := by
  unfold admitted admitFrame at h
  split at h
  · simp at h
  · rename_i x hx
    cases hp : a.path with
    | direct t => simp [hp] at h
    | copy dest cap res st => exact ⟨x, hx, dest, cap, res, st, rfl⟩

/-- An image of `admitFrame` exists only after a pre-acquisition pass on a copy path, and it is the
source's admitted bytes under the carried classification. -/
theorem admit_image (ctx : ProfileContext) (m : ProfileMode) (a : Agreement) (f : Frame)
    (copy : CopyObservation) (img : Image) (h : (admitFrame ctx m a f copy).image = some img) :
    precheck ctx m a f = .ok img.extent ∧ img.image = f.packet.bytes ∧
      img.writer = f.writer ∧ img.copy = copy ∧ img.writerChecked = (img.extent == .value) ∧
      (∃ cap res st, a.path = .copy img.address cap res st) ∧
      (admitFrame ctx m a f copy).trace = [f.packet.bytes.length] := by
  unfold admitFrame at h ⊢
  split at h
  · simp at h
  · rename_i x hx
    cases hp : a.path with
    | direct t => simp [hp] at h
    | copy dest cap res st =>
      simp only [hp, Option.some.injEq] at h
      subst h
      simp [hx]

/-- Post-copy check 1 is its own outcome: on an admitted copy route an unstable copy is refused
as `.storage` (`.nativeShape`) AFTER the one copy pass, with one check-1 evaluation. -/
theorem unstable_copy_refused (ctx : ProfileContext) (m : ProfileMode) (a : Agreement) (f : Frame)
    (dest cap : Nat) (res st : Bool) (path : a.path = .copy dest cap res st) (x : AdmittedExtent)
    (ok : precheck ctx m a f = .ok x) :
    let r := admitted ctx m a f .unstable
    r.1.outcome = .error .storage ∧ r.2 = [f.packet.bytes.length] ∧
      r.1.probes.privateAccessChecks = 1 ∧
      r.1.charge = some ⟨a.route, .storage, .nativeShape, 1, .deferred⟩ := by
  simp [admitted, admitFrame, ok, path, admitCopy, privateAccessOK, profileReject,
    profileCounterFor, mergeProbes]

/-- `assessCopy` and `assessProfile` are the same transition. -/
theorem assess_copy_is_assess_profile (ctx : ProfileContext) (m : ProfileMode) (a : Agreement)
    (f : Frame) (now : Option Nat) (op : Unit → Bool) (created ttl : Option Nat)
    (copy : CopyObservation) :
    (assessCopy ctx m a f now op created ttl copy).1 =
      assessProfile ctx m a f now op created ttl copy :=
  rfl

/-- A failed tie on a call that is not due reads no payload and leaves the call unchanged. -/
theorem failed_tie_zero_reads (ctx : ProfileContext) (c : UPProtocol.Wires.Rpc.Client)
    (tie : ResponseTie) (a : Agreement) (f : Frame) (now : Option Nat)
    (op : Unit → Bool) (created ttl : Option Nat) (copy : CopyObservation)
    (why : TieRefusal) (timely : callDue c now = false)
    (bad : decideTenure c tie = .error why) :
    let r := assessCopy ctx (.reply c tie) a f now op created ttl copy
    r.2 = [] ∧ r.1.outcome = .error .tie ∧ r.1.client = some {call := c} ∧
      r.1.charge = none ∧ r.1.tieDebit = some why ∧ r.1.gates = [] ∧
      r.1.completion = none ∧ r.1.probes.wireInvocations = 0 := by
  simp [assessCopy, assessRoute, transition, timely, bad]

/-- On a due call (strictly after `D`, or with a failed wall read) the call expires first and the
arriving frame is the one execution debit `late`. No gate is entered, so membership is never
consulted; nothing is read or copied, no frame debit is posted, and the expiry names the cause
the call already had (`req~ssr-rpc-ttl-end-names-last-refusal~3`,
`req~ssr-clock-failure-no-frame-refusal~1`). -/
theorem due_reply_expires_first (ctx : ProfileContext) (c : UPProtocol.Wires.Rpc.Client)
    (tie : ResponseTie) (a : Agreement) (f : Frame) (now : Option Nat)
    (op : Unit → Bool) (created ttl : Option Nat) (copy : CopyObservation)
    (due : callDue c now = true) :
    let t := transition ctx (.reply c tie) a f now op created ttl copy
    t.trace = [] ∧ t.image = none ∧ t.report.outcome = .error .tie ∧
      t.report.tieDebit = some .late ∧ t.report.charge = none ∧ t.report.gates = [] ∧
      t.report.completion = none ∧ t.report.probes.wireInvocations = 0 ∧
      ∃ u, t.report.client = some u ∧ u.call.openCall = false ∧ u.call.last = c.last ∧
        u.call.advisory = c.advisory ∧ u.timeout = some (UPProtocol.Wires.Rpc.timeoutName c) := by
  have h := arbitrate_due_expires_first (α := Unit) c now .timer due
  simp only [arbitrateStep, due, ↓reduceIte] at h
  simp only [transition, due, ↓reduceIte]
  exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, _, rfl, h.2.1,
    h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- The transition makes its copy pass, holds its image and reaches its verdict exactly as
admission did, whenever it holds an image or made a pass: every common gate let the frame
through. -/
theorem transition_from_admit (ctx : ProfileContext) (m : ProfileMode) (a : Agreement) (f : Frame)
    (now : Option Nat) (op : Unit → Bool) (created ttl : Option Nat) (copy : CopyObservation)
    (h : (transition ctx m a f now op created ttl copy).trace ≠ [] ∨
      (transition ctx m a f now op created ttl copy).image.isSome = true) :
    (transition ctx m a f now op created ttl copy).trace = (admitFrame ctx m a f copy).trace ∧
    (transition ctx m a f now op created ttl copy).image = (admitFrame ctx m a f copy).image ∧
    (transition ctx m a f now op created ttl copy).report.outcome =
      (admitFrame ctx m a f copy).report.outcome := by
  cases m with
  | plain =>
    by_cases hop : op () = true <;> simp_all [transition, profileReject]
  | ingress t =>
    by_cases hm : member t.table.plan f.packet.sender = true <;>
    by_cases ht : op () = true <;>
    by_cases hp : encodingExit a f.packet = .matched <;>
    simp_all [transition, UPProtocol.Wires.Rpc.screen, profileReject]
  | reply c tie =>
    cases hd : callDue c now with
    | true => simp [transition, hd] at h
    | false =>
      cases hc : decideTenure c tie with
      | error why => simp [transition, hd, hc] at h
      | ok token =>
        by_cases hm : member c.plan f.packet.sender = true <;>
        cases hv : profileTime c.deadline ⟨now, created, ttl, op ()⟩ <;>
        by_cases hp : encodingExit a f.packet = .matched <;>
        simp_all [transition, UPProtocol.Wires.Rpc.screen, profileReject, lateReport]

/-- A copy pass of the full transition happens only when every common gate let the frame
through to admission: the reads and the verdict are then exactly admission's. -/
theorem assess_reads_checked (ctx : ProfileContext) (m : ProfileMode) (a : Agreement) (f : Frame)
    (now : Option Nat) (op : Unit → Bool) (created ttl : Option Nat) (copy : CopyObservation)
    (h : (assessRoute ctx m a f now op created ttl copy).2 ≠ []) :
    (assessRoute ctx m a f now op created ttl copy).2 = (admitted ctx m a f copy).2 ∧
    (assessRoute ctx m a f now op created ttl copy).1.outcome =
      (admitted ctx m a f copy).1.outcome := by
  obtain ⟨h1, _, h3⟩ := transition_from_admit ctx m a f now op created ttl copy (.inl h)
  exact ⟨h1, h3⟩

/-- An acquisition projected from a transition record holds exactly that record's image and
verdict. -/
theorem acquire_of_some (ctx : ProfileContext) (m : ProfileMode) (a : Agreement) (f : Frame)
    (now : Option Nat) (op : Unit → Bool) (created ttl : Option Nat) (copy : CopyObservation)
    (t : Transition) (ht : transition ctx m a f now op created ttl copy = t)
    (x : Acquired ctx m a) (h : acquireOf ctx m a f now op created ttl copy t ht = some x) :
    t.image = some x.data ∧ x.verdict = t.report.outcome := by
  unfold acquireOf at h
  split at h
  · simp at h
  · rename_i img hi
    split at h
    · cases h; exact ⟨hi, rfl⟩
    · simp at h

/-- A transition record without an image projects no acquisition. -/
theorem acquire_of_none (ctx : ProfileContext) (m : ProfileMode) (a : Agreement) (f : Frame)
    (now : Option Nat) (op : Unit → Bool) (created ttl : Option Nat) (copy : CopyObservation)
    (t : Transition) (ht : transition ctx m a f now op created ttl copy = t)
    (hi : t.image = none) : acquireOf ctx m a f now op created ttl copy t ht = none := by
  cases h : acquireOf ctx m a f now op created ttl copy t ht with
  | none => rfl
  | some x =>
    have := (acquire_of_some ctx m a f now op created ttl copy t ht x h).1
    rw [hi] at this; cases this

/-- A wrong tenure, a closed call or a due call is never acquired: no image of such a frame
exists. -/
theorem failed_tie_not_acquired (ctx : ProfileContext) (c : UPProtocol.Wires.Rpc.Client)
    (tie : ResponseTie) (a : Agreement) (f : Frame) (now : Option Nat)
    (op : Unit → Bool) (created ttl : Option Nat) (copy : CopyObservation)
    (why : TieRefusal) (bad : callDue c now = true ∨ decideTenure c tie = .error why) :
    acquireCopy ctx (.reply c tie) a f now op created ttl copy = none := by
  refine acquire_of_none _ _ _ _ _ _ _ _ _ _ _ ?_
  cases hd : callDue c now with
  | true => simp [transition, hd]
  | false =>
    rcases bad with due | bad
    · rw [hd] at due; cases due
    · simp [transition, hd, bad]

/-- `receiveCopy_trace_exact` (PRECHECK B07, ODD-B-B14): on the public transition, a frame
refused by the pre-acquisition admission (including a definite Value whose writer identity is
missing or wrong) makes no copy pass, holds no image and yields no view, and `receiveCopy`
reports exactly the one transition's report. -/
theorem receive_copy_trace_exact (store : LeaseStore)
    (ctx : ProfileContext) (m : ProfileMode) (a : Agreement) (f : Frame)
    (now : Option Nat) (op : Unit → Bool) (created ttl : Option Nat) (copy : CopyObservation)
    (r : ProfileReport) (fail : precheck ctx m a f = .error r) :
    (assessRoute ctx m a f now op created ttl copy).2 = [] ∧
      (transition ctx m a f now op created ttl copy).image = none ∧
      acquireCopy ctx m a f now op created ttl copy = none ∧
      (receiveCopy store ctx m a f now op created ttl copy).2 = none ∧
      (receiveCopy store ctx m a f now op created ttl copy).1 =
        (assessRoute ctx m a f now op created ttl copy).1 := by
  have hadm := precheck_zero_reads ctx m a f copy r fail
  have himg : (transition ctx m a f now op created ttl copy).image = none := by
    cases hi : (transition ctx m a f now op created ttl copy).image with
    | none => rfl
    | some img =>
      have := (transition_from_admit ctx m a f now op created ttl copy
        (.inr (by simp [hi]))).2.1
      rw [hi, hadm.2] at this; cases this
  have htr : (assessRoute ctx m a f now op created ttl copy).2 = [] := by
    cases ht : (assessRoute ctx m a f now op created ttl copy).2 with
    | nil => rfl
    | cons y ys =>
      have := (assess_reads_checked ctx m a f now op created ttl copy (by simp [ht])).1
      rw [ht, hadm.1] at this; cases this
  have hacq : acquireCopy ctx m a f now op created ttl copy = none :=
    acquire_of_none _ _ _ _ _ _ _ _ _ _ _ himg
  refine ⟨htr, himg, hacq, ?_, rfl⟩
  simp only [receiveCopy, acquire_of_none _ _ _ _ _ _ _ _ _ _ _ himg, Option.bind_none]

/-- Even a manually assembled frame must fit the enclosing layout before admission. -/
theorem precheck_payload_contained (ctx : ProfileContext) (m : ProfileMode) (a : Agreement)
    (f : Frame) (x : AdmittedExtent) (ok : precheck ctx m a f = .ok x) :
    payloadContained ctx f = true := by
  have h := precheck_access ctx m a f x ok
  unfold legalAccessOK at h
  split at h <;> simp at h
  · exact h.2.1
  · exact h.1.1.1.1

/-- Any observed copy pass fits its binding extent, including a nonzero payload offset. -/
theorem copy_interval_bound (ctx : ProfileContext) (m : ProfileMode) (a : Agreement)
    (f : Frame) (now : Option Nat) (op : Unit → Bool) (created ttl : Option Nat)
    (copy : CopyObservation) (n : Nat) (c d : Span) (res race : Bool)
    (mech : res && race = true) (fits : c.offset + c.size ≤ n ∧ d.offset + d.size ≤ n)
    (src : f.records = .acquired n c d res race mech fits)
    (pass : (assessRoute ctx m a f now op created ttl copy).2 ≠ []) :
    ctx.sharedPayloadOffset.getD (recordEnd c d) + f.packet.bytes.length ≤ n := by
  rw [(assess_reads_checked ctx m a f now op created ttl copy pass).1] at pass
  obtain ⟨x, ok, _⟩ := admitted_reads_ne_nil ctx m a f copy pass
  have h := precheck_payload_contained ctx m a f x ok
  simp only [payloadContained, src, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2.2.1

/-- An out-of-bounds interval prevents copying, wire access and views in every mode, even
when a matching lease was installed and the independently reported capacity suffices. -/
theorem uncontained_no_exposure (store : LeaseStore) (ctx : ProfileContext) (m : ProfileMode)
    (a : Agreement) (f : Frame) (now : Option Nat) (op : Unit → Bool)
    (created ttl : Option Nat) (copy : CopyObservation) (bad : payloadContained ctx f = false) :
    let t := transition ctx m a f now op created ttl copy
    t.trace = [] ∧ t.image = none ∧ t.report.probes.payloadCopies = 0 ∧
      t.report.probes.wireInvocations = 0 ∧ t.report.verified = none ∧
      (receiveCopy store ctx m a f now op created ttl copy).2 = none := by
  cases hp : precheck ctx m a f with
  | ok x => exact absurd (precheck_payload_contained ctx m a f x hp) (by simp [bad])
  | error r =>
    obtain ⟨tr, im, _, view, _⟩ :=
      receive_copy_trace_exact store ctx m a f now op created ttl copy r hp
    have early : r.probes.payloadCopies = 0 ∧ r.probes.wireInvocations = 0 ∧
        r.verified = none := by
      unfold precheck at hp
      repeat' split at hp
      all_goals cases hp <;> simp [profileReject]
    refine ⟨tr, im, ?_, ?_, ?_, view⟩
    all_goals
      cases m with
      | plain =>
        cases hop : op () <;> simp [transition, hop, admitFrame, hp, profileReject, early]
      | ingress t =>
        cases hm : member t.table.plan f.packet.sender <;>
        cases ht : op () <;> cases he : encodingExit a f.packet <;>
          simp [transition, UPProtocol.Wires.Rpc.screen, hm, ht, he, admitFrame, hp,
            profileReject, early]
      | reply c tie =>
        cases hd : callDue c now with
        | true => simp [transition, hd]
        | false =>
          cases hc : decideTenure c tie with
          | error why => simp [transition, hd, hc]
          | ok token =>
            cases hm : member c.plan f.packet.sender <;>
            cases hv : profileTime c.deadline ⟨now, created, ttl, op ()⟩ <;>
            cases he : encodingExit a f.packet <;>
              simp [transition, hd, hc, UPProtocol.Wires.Rpc.screen, hm, hv, he, admitFrame,
                hp, lateReport, profileReject, early]

/-! ## Probes of one copy-route admission -/

/-- `admit_copy_probes` (ODD-B-B14): an admitted copy-route frame makes exactly one shared-source
pass, one extent comparison, one identifier comparison when the route is unprotected (none on a
protected route, which carries the protection gate's verdict), one check-1 evaluation, and logs
the pass as header staging on an equal-extent response or as one Value payload copy on a
definite Value. -/
theorem admit_copy_probes (ctx : ProfileContext) (m : ProfileMode) (a : Agreement) (f : Frame)
    (copy : CopyObservation) (dest cap : Nat) (res st : Bool)
    (path : a.path = .copy dest cap res st) (x : AdmittedExtent)
    (ok : precheck ctx m a f = .ok x) :
    let p := (admitFrame ctx m a f copy).report.probes
    (admitFrame ctx m a f copy).trace = [f.packet.bytes.length] ∧
      p.encodingComparisons = (if header m.core = 0 then 1 else 0) ∧ p.extentComparisons = 1 ∧
      p.privateAccessChecks = 1 ∧ p.headerStaging = (if x = .tie then 1 else 0) ∧
      p.valuePayloadCopies = (if x = .value then 1 else 0) := by
  cases x <;> simp [admitFrame, ok, path, mergeProbes, admissionProbes]

/-- A header-only judgement makes no writer comparison. -/
theorem judge_header_no_writer_probe (ctx : ProfileContext) (m : ProfileMode) (a : Agreement)
    (x : AdmittedExtent) (c : UPProtocol.Wires.Rpc.Packet) (bs : Bytes) (addr : Nat)
    (w : Option Writer) (carried : Bool) (hBr : x.branch bs = .headerOnly) :
    (judge ctx m a x c bs addr w carried).probes.writerComparisons = 0 := by
  simp only [judge, hBr]
  unfold wireStage
  split
  · rfl
  all_goals (dsimp only; split <;> rfl)

/-- `admit_header_no_writer_probe` (`req~wire-native-agreement~3`): a provisional header-only
response makes no writer layout or ABI comparison on either path, whatever its writer evidence. -/
theorem admit_header_no_writer_probe (ctx : ProfileContext) (m : ProfileMode) (a : Agreement)
    (f : Frame) (copy : CopyObservation) (ok : precheck ctx m a f = .ok .header) :
    (admitFrame ctx m a f copy).report.probes.writerComparisons = 0 := by
  have hj := fun c bs addr w carried =>
    judge_header_no_writer_probe ctx m a .header c bs addr w carried rfl
  unfold admitFrame
  simp only [ok]
  cases a.path with
  | direct t =>
    simp only [mergeProbes]
    unfold gate
    split
    · split <;> simp [hj]
    · simp [hj]
  | copy dest cap res st =>
    simp only [mergeProbes, admitCopy]
    split
    · simp [profileReject]
    · unfold gate
      split
      · split <;> simp [hj]
      · simp [hj]

/-- `admit_tie_identity_refused` (cross-lane W01/W02 tie case): on a copy route an equal-extent
(`E = H`) response whose private header selects the Value branch and whose writer evidence is
missing is refused under `.writer` with one check-4 writer comparison and one charge; the single
pass was private header staging and no Value payload was copied. -/
theorem admit_tie_identity_refused (ctx : ProfileContext) (m : ProfileMode) (a : Agreement)
    (f : Frame)
    (dest cap : Nat) (res st : Bool) (path : a.path = .copy dest cap res st)
    (ok : precheck ctx m a f = .ok .tie)
    (acc : privateAccessOK a dest f.packet.bytes f.packet.bytes.length .stable = true)
    (sel : AdmittedExtent.tie.branch f.packet.bytes = .value) (noWriter : f.writer = none) :
    let r := (admitFrame ctx m a f .stable).report
    r.outcome = .error .writer ∧
      r.charge = some ⟨a.route, .writer, .nativeAgreement, 1, .deferred⟩ ∧
      r.probes.writerComparisons = 1 ∧ r.probes.headerStaging = 1 ∧
      r.probes.valuePayloadCopies = 0 ∧
      (admitFrame ctx m a f .stable).trace = [f.packet.bytes.length] := by
  simp [admitFrame, ok, path, admitCopy, acc, judge, sel, noWriter, gate, profileReject,
    profileCounterFor, mergeProbes]

/-! ## Validated images -/

/-- Every acquired image is the image of a full transition that admitted the frame: that
transition made exactly this copy pass of the frame's own bytes, under the frame's own writer,
and reached exactly the recorded verdict. -/
theorem acquired_is_transition (ctx : ProfileContext) (m : ProfileMode) (a : Agreement)
    (x : Acquired ctx m a) :
    ∃ (f : Frame) (now : Option Nat) (op : Unit → Bool) (created ttl : Option Nat),
      (transition ctx m a f now op created ttl x.copy).image = some x.data ∧
      (transition ctx m a f now op created ttl x.copy).trace = [f.packet.bytes.length] ∧
      (transition ctx m a f now op created ttl x.copy).report.outcome = x.verdict ∧
      precheck ctx m a f = .ok x.extent ∧ x.writer = f.writer ∧ x.image = f.packet.bytes := by
  simp only [Acquired.copy, Acquired.extent, Acquired.writer, Acquired.image]
  obtain ⟨f, now, op, created, ttl, hi, ho⟩ := x.admitted
  refine ⟨f, now, op, created, ttl, hi, ?_, ho, ?_⟩
  · obtain ⟨htr, himg, _⟩ := transition_from_admit ctx m a f now op created ttl x.data.copy
      (.inr (by simp [hi]))
    rw [hi] at himg
    rw [htr]
    exact (admit_image ctx m a f x.data.copy x.data himg.symm).2.2.2.2.2.2
  · obtain ⟨_, himg, _⟩ := transition_from_admit ctx m a f now op created ttl x.data.copy
      (.inr (by simp [hi]))
    rw [hi] at himg
    obtain ⟨hp, hb, hw, _⟩ := admit_image ctx m a f x.data.copy x.data himg.symm
    exact ⟨hp, hw, hb⟩

/-- An image view exists only for an acquisition whose own transition accepted a Value, under
its recorded writer. -/
theorem validate_image_checked (store : LeaseStore)
    (ctx : ProfileContext) (m : ProfileMode) (a : Agreement)
    (x : Acquired ctx m a) (w : Option Writer) (v : ImageView ctx m a)
    (ok : validateImage store ctx m a x w = some v) :
    w = x.writer ∧ v.acquired = x ∧ x.verdict = .ok v.shape ∧ v.shape.value = true := by
  unfold validateImage at ok
  split at ok
  · simp at ok
  · rename_i hw
    split at ok
    · simp at ok
    · rename_i shape h
      split at ok
      · cases ok; exact ⟨(not_or.mp hw).1 |> Classical.not_not.mp, rfl, h, by assumption⟩
      · simp at ok

/-- Every typed read rests on the full transition that admitted the frame on the same profile
context, mode (tenure or replay table) and agreement, made its copy pass and accepted it as
this Value, under the frame's own writer. Nothing was judged a second time. -/
theorem view_from_accepted_transition (store : LeaseStore)
    (ctx : ProfileContext) (m : ProfileMode) (a : Agreement)
    (x : Acquired ctx m a) (w : Option Writer) (v : ImageView ctx m a)
    (ok : validateImage store ctx m a x w = some v) :
    ∃ (f : Frame) (now : Option Nat) (op : Unit → Bool) (created ttl : Option Nat),
      (transition ctx m a f now op created ttl x.copy).trace = [f.packet.bytes.length] ∧
      (transition ctx m a f now op created ttl x.copy).report.outcome = .ok v.shape ∧
      w = f.writer := by
  obtain ⟨hw, _, hchk, _⟩ := validate_image_checked store ctx m a x w v ok
  obtain ⟨f, now, op, created, ttl, _, hr, hout, _, hfw, _⟩ := acquired_is_transition ctx m a x
  exact ⟨f, now, op, created, ttl, hr, hout.trans hchk, hw.trans hfw⟩

/-- Replacement writer evidence yields no view. -/
theorem replacement_writer_no_view (store : LeaseStore)
    (ctx : ProfileContext) (m : ProfileMode) (a : Agreement)
    (x : Acquired ctx m a) (w : Option Writer) (other : w ≠ x.writer) :
    validateImage store ctx m a x w = none := by
  simp [validateImage, other]

/-- A refused transition (for example a corrupted CRC) yields no view and hence no typed read. -/
theorem refused_image_no_view (store : LeaseStore)
    (ctx : ProfileContext) (m : ProfileMode) (a : Agreement)
    (x : Acquired ctx m a) (why : Refusal) (bad : x.verdict = .error why) :
    validateImage store ctx m a x x.writer = none := by
  unfold validateImage
  split
  · rfl
  split
  · rfl
  · rename_i h; rw [bad] at h; cases h

/-- Evidence is complete exactly when each of the six checks passed. -/
theorem complete_iff (ev : ValueEvidence) :
    ev.complete = true ↔ ev.accessChecked = true ∧ ev.addressChecked = true ∧
      ev.extentChecked = true ∧ ev.writerChecked = true ∧ ev.alignmentChecked = true ∧
      ev.pathChecked = true := by
  simp [ValueEvidence.complete, and_assoc]

/-- A judged Value that passed the writer check either carried the definite-Value writer
evidence from acquired metadata or compared matching writer evidence at check 4. -/
theorem judge_writer_checked (ctx : ProfileContext) (m : ProfileMode) (a : Agreement)
    (x : AdmittedExtent) (c : UPProtocol.Wires.Rpc.Packet) (bs : Bytes) (addr : Nat)
    (w : Option Writer) (carried : Bool)
    (hw : (judge ctx m a x c bs addr w carried).evidence.writerChecked = true) :
    carried = true ∨ w.any (matchesWriter a) = true := by
  unfold judge at hw
  split at hw
  · rw [wire_stage_evidence] at hw; simp at hw
  · dsimp only at hw
    split at hw
    · simp [profileReject] at hw
    · rename_i good
      cases carried <;> simp_all

/-- An accepting gate passes its report through unchanged. -/
theorem gate_ok_eq (route : String) (r : ProfileReport) (s : Shape)
    (ok : (gate route r).outcome = .ok s) : gate route r = r := by
  unfold gate at ok ⊢
  cases ho : r.outcome with
  | error why => simp [ho] at ok
  | ok shape =>
    simp only [ho] at ok ⊢
    by_cases hc : ((shape.value && !r.evidence.complete) || r.verified.isNone) = true
    · simp [hc, profileReject] at ok
    · simp only [Bool.not_eq_true] at hc
      simp [hc]

/-- The gate accepts a Value only with complete evidence and a verified row. -/
theorem gate_value_complete (route : String) (r : ProfileReport) (s : Shape)
    (ok : (gate route r).outcome = .ok s) (val : s.value = true) :
    (gate route r).evidence.complete = true := by
  have he := gate_ok_eq route r s ok
  rw [he] at ok ⊢
  cases hc : r.evidence.complete
  · exfalso
    have hg : gate route r =
        { profileReject route .storage r.evidence with update := r.update, probes := r.probes } :=
      by simp [gate, ok, val, hc]
    rw [he] at hg
    rw [hg] at ok
    simp [profileReject] at ok
  · rfl

/-- The gate accepts only reports carrying their verified row. -/
theorem gate_verified (route : String) (r : ProfileReport) (s : Shape)
    (ok : (gate route r).outcome = .ok s) : (gate route r).verified.isSome = true := by
  have he := gate_ok_eq route r s ok
  rw [he] at ok ⊢
  cases hv : r.verified
  · exfalso
    have hg : gate route r =
        { profileReject route .storage r.evidence with update := r.update, probes := r.probes } :=
      by simp [gate, ok, hv]
    rw [he] at hg
    rw [hg] at ok
    simp [profileReject] at ok
  · rfl

/-- An accepted Value of an admission with an image had matching writer evidence recorded at
acquisition, whether the comparison ran on acquired metadata or at check 4. -/
theorem admit_value_writer (ctx : ProfileContext) (m : ProfileMode) (a : Agreement) (f : Frame)
    (copy : CopyObservation) (img : Image) (hi : (admitFrame ctx m a f copy).image = some img)
    (s : Shape) (ok : (admitFrame ctx m a f copy).report.outcome = .ok s) (val : s.value = true) :
    img.writer.any (matchesWriter a) = true := by
  obtain ⟨hp, _, hw, _, hwc, ⟨cap, res, st, hpath⟩, _⟩ := admit_image ctx m a f copy img hi
  have hout : (admitCopy ctx m a img.extent { f.packet with bytes := [] } f.packet.bytes
      img.address f.writer copy f.packet.bytes.length (img.extent == .value)).outcome = .ok s := by
    simpa [admitFrame, hp, hpath] using ok
  unfold admitCopy at hout
  split at hout
  · simp [profileReject] at hout
  · have hc := gate_value_complete _ _ _ hout val
    rw [gate_ok_eq _ _ _ hout] at hc
    have hwc' := ((complete_iff _).mp hc).2.2.2.1
    rcases judge_writer_checked ctx m a _ _ _ _ _ _ hwc' with hcar | hmatch
    · have hv : img.extent = .value := by simpa using hcar
      rw [hv] at hp
      rw [hw]; exact precheck_value_writer ctx m a f hp
    · rw [hw]; exact hmatch

/-- A writerless acquisition never yields a view: every accepted Value needs writer evidence
recorded at acquisition. -/
theorem writerless_no_view (store : LeaseStore)
    (ctx : ProfileContext) (m : ProfileMode) (a : Agreement)
    (x : Acquired ctx m a) (w : Option Writer) (noWriter : x.writer = none) :
    validateImage store ctx m a x w = none := by
  cases hv : validateImage store ctx m a x w with
  | none => rfl
  | some v =>
    exfalso
    obtain ⟨_, _, hchk, hval⟩ := validate_image_checked store ctx m a x w v hv
    obtain ⟨f, now, op, created, ttl, hi, _, hout, _⟩ := acquired_is_transition ctx m a x
    obtain ⟨_, himg, hrep⟩ := transition_from_admit ctx m a f now op created ttl x.copy
      (.inr (by simp [hi]))
    rw [hi] at himg
    have hok : (admitFrame ctx m a f x.copy).report.outcome = .ok v.shape := by
      rw [← hrep, hout, hchk]
    have := admit_value_writer ctx m a f x.copy x.data himg.symm v.shape hok hval
    simp [Acquired.writer] at noWriter
    simp [noWriter] at this

/-- A revoked image cannot be read in the current store, including on deferred return. -/
theorem released_image_unreadable {ctx : ProfileContext} {m : ProfileMode} {a : Agreement}
    (store : LeaseStore) (v : ImageView ctx m a) (dead : Revoked store v.acquired.key)
    (name : List String) (i : Nat) : readImageIn store v name i = none := by
  obtain ⟨l, key, owner⟩ := dead
  simp [readImageIn, installed, key, owner, guard]

/-- A store holding no lease at the image's own storage identity refuses every typed read. -/
theorem read_in_store_requires_lease {ctx : ProfileContext} {m : ProfileMode} {a : Agreement}
    (store : LeaseStore) (v : ImageView ctx m a) (absent : store v.acquired.key = none)
    (name : List String) (i : Nat) : readImageIn store v name i = none := by
  simp [readImageIn, installed, absent, guard]

/-- `receiveCopy` reports exactly the transition's report (with its single client or replay
update), and any view it issues is projected from that same transition record's acquisition. -/
theorem receive_copy_view (store : LeaseStore)
    (ctx : ProfileContext) (m : ProfileMode) (a : Agreement) (f : Frame)
    (now : Option Nat) (op : Unit → Bool) (created ttl : Option Nat) (copy : CopyObservation)
    (v : ImageView ctx m a)
    (hv : (receiveCopy store ctx m a f now op created ttl copy).2 = some v) :
    (receiveCopy store ctx m a f now op created ttl copy).1 =
      (assessRoute ctx m a f now op created ttl copy).1 ∧
    ∃ x : Acquired ctx m a, acquireCopy ctx m a f now op created ttl copy = some x ∧
      validateImage store ctx m a x x.writer = some v := by
  refine ⟨rfl, ?_⟩
  simp only [receiveCopy, Option.bind_eq_some_iff] at hv
  exact hv

/-! ## Non-null storage and the header-only alignment boundary -/

/-- Legal access implies a non-null source allocation inside the platform address space. -/
theorem legal_access_non_null (ctx : ProfileContext) (a : Agreement) (f : Frame)
    (ok : legalAccessOK ctx a f = true) :
    f.base ≠ 0 ∧ f.base < ctx.addressLimit ∧ f.base + f.capacity ≤ ctx.addressLimit := by
  unfold legalAccessOK at ok
  split at ok <;> simp at ok <;> omega

/-- An admitted frame (any accepted outcome on either path) never sits at the null
address, even with a zero-byte value. -/
theorem admitted_base_non_null (ctx : ProfileContext) (m : ProfileMode) (a : Agreement) (f : Frame)
    (copy : CopyObservation) (s : Shape) (ok : (admitted ctx m a f copy).1.outcome = .ok s) :
    f.base ≠ 0 := by
  cases hp : precheck ctx m a f with
  | error r =>
    obtain ⟨why, hw⟩ := precheck_refuses ctx m a f r hp
    simp [admitted, admitFrame, hp, hw] at ok
  | ok x => exact (legal_access_non_null ctx a f (precheck_access ctx m a f x hp)).1

/-- On the Value branch with matching writer, judging at the null address is refused before
any field access. -/
theorem judge_value_null_refused (ctx : ProfileContext) (m : ProfileMode) (a : Agreement)
    (x : AdmittedExtent) (c : UPProtocol.Wires.Rpc.Packet) (bs : Bytes) (w : Option Writer)
    (hSel : x.branch bs = .value) (hw : w.any (matchesWriter a) = true)
    (peer : ctx.peerWriter.any (matchesWriter a) = true) :
    (judge ctx m a x c bs 0 w).outcome = .error .storage := by
  simp [judge, hSel, hw, peer, profileReject]

/-- `req~wire-native-agreement~3`: the header-only branch performs no outer-address alignment
check and forms no inner address: it proceeds directly to the wire stage at ANY address, for
example base `65` with `A = 2`. -/
theorem header_only_no_outer_alignment (ctx : ProfileContext) (m : ProfileMode) (a : Agreement)
    (x : AdmittedExtent) (control : UPProtocol.Wires.Rpc.Packet) (bytes : Bytes)
    (address : Nat) (writer : Option Writer) (hBr : x.branch bytes = .headerOnly) :
    judge ctx m a x control bytes address writer =
      wireStage m a { control with bytes }
        { accessChecked := true, pathChecked := true, extentChecked := true } a.route := by
  simp [judge, hBr]

/-- (`req~ssr-integrity-composition-value-branch-checks~2`,
`req~ssr-integrity-composition-outer-address-checked~2`,
`req~ssr-integrity-composition-outer-address-refused~1`, `req~wire-native-agreement~3`): on
the Value branch, when writer layout and ABI checks pass, a misaligned outer payload address
(`address % alignment ≠ 0`, for example `65` with `A = 2`) is refused as `.storage` with
profile counter `.nativeShape` and `addressChecked = false`. -/
theorem value_branch_misaligned_outer_refused (ctx : ProfileContext) (m : ProfileMode)
    (a : Agreement)
    (x : AdmittedExtent) (control : UPProtocol.Wires.Rpc.Packet) (bytes : Bytes)
    (address : Nat) (writer : Option Writer) (hVal : x.branch bytes = .value)
    (hWriter : writer.any (matchesWriter a) = true)
    (peer : ctx.peerWriter.any (matchesWriter a) = true)
    (hMisalign : address % a.expected.alignment ≠ 0) :
    let rep := judge ctx m a x control bytes address writer
    rep.outcome = .error .storage ∧
    rep.charge = some ⟨a.route, .storage, .nativeShape, 1, .deferred⟩ ∧
    rep.evidence.addressChecked = false := by
  simp [judge, hVal, hWriter, peer, hMisalign, profileReject, profileCounterFor]

/-! ## Value evidence, verified rows and publication -/

/-- Admission on either path never yields a Value without complete evidence. -/
theorem admitted_value_complete (ctx : ProfileContext) (m : ProfileMode) (a : Agreement) (f : Frame)
    (copy : CopyObservation) (s : Shape) (ok : (admitted ctx m a f copy).1.outcome = .ok s)
    (val : s.value = true) : (admitted ctx m a f copy).1.evidence.complete = true := by
  cases hp : precheck ctx m a f with
  | error r =>
    obtain ⟨why, hw⟩ := precheck_refuses ctx m a f r hp
    simp [admitted, admitFrame, hp, hw] at ok
  | ok x =>
    simp only [admitted, admitFrame, hp] at ok ⊢
    cases hpath : a.path with
    | direct t =>
      simp only [hpath] at ok ⊢
      exact gate_value_complete _ _ s ok val
    | copy dest cap res st =>
      simp only [hpath, admitCopy] at ok ⊢
      split at ok
      · simp [profileReject] at ok
      · rename_i hacc
        simp only [hacc]
        exact gate_value_complete _ _ s ok val

/-- The judged packet of a judgement is the given control data with exactly the judged bytes. -/
theorem judge_verified (ctx : ProfileContext) (m : ProfileMode) (a : Agreement) (x : AdmittedExtent)
    (c : UPProtocol.Wires.Rpc.Packet) (bs : Bytes) (addr : Nat) (w : Option Writer)
    (carried : Bool := false) :
    (judge ctx m a x c bs addr w carried).verified = none ∨
      (judge ctx m a x c bs addr w carried).verified = some {c with bytes := bs} := by
  have ws : ∀ ev, (wireStage m a {c with bytes := bs} ev a.route).verified = none ∨
      (wireStage m a {c with bytes := bs} ev a.route).verified = some {c with bytes := bs} := by
    intro ev
    unfold wireStage
    split
    · exact .inr rfl
    all_goals (dsimp only; split <;> first | exact .inl rfl | exact .inr rfl)
  unfold judge
  repeat' (first
    | exact .inl rfl
    | exact ws _
    | (dsimp only; split)
    | split)

/-- On a copy route, any verified row of admission is the private image under the acquired
control data: no later observation reads the shared source. -/
theorem copy_verified_is_image (ctx : ProfileContext) (m : ProfileMode) (a : Agreement) (f : Frame)
    (copy : CopyObservation) (dest cap : Nat) (res st : Bool)
    (path : a.path = .copy dest cap res st) (x : AdmittedExtent)
    (ok : precheck ctx m a f = .ok x) :
    (admitted ctx m a f copy).1.verified = none ∨
      (admitted ctx m a f copy).1.verified = some f.packet := by
  simp only [admitted, admitFrame, ok, path, admitCopy]
  split
  · exact .inl rfl
  · unfold gate
    split
    · split
      · exact .inl rfl
      · simpa using judge_verified ctx m a x {f.packet with bytes := []}
          f.packet.bytes dest f.writer (x == .value)
    · simpa using judge_verified ctx m a x {f.packet with bytes := []}
          f.packet.bytes dest f.writer (x == .value)

/-- A decided completion comes from a verified row. -/
theorem response_decision_verified (r : ProfileReport) (o : UPProtocol.Wires.Rpc.Outcome Shape)
    (h : (responseDecision r).toOption = some o) :
    ∃ p shape, r.verified = some p ∧ o = UPProtocol.Wires.Rpc.outcome p shape none := by
  unfold responseDecision at h
  split at h
  · simp [Except.toOption] at h
  · rename_i shape p _ hv
    exact ⟨p, shape, hv, by simp [Except.toOption] at h; exact h.symm⟩
  · simp [Except.toOption] at h

/-- An accepted RPC completion is classified from the verified row only. -/
theorem completion_from_verified (ctx : ProfileContext) (c : UPProtocol.Wires.Rpc.Client)
    (tie : ResponseTie) (a : Agreement) (f : Frame) (now : Option Nat)
    (op : Unit → Bool) (created ttl : Option Nat) (copy : CopyObservation)
    (o : UPProtocol.Wires.Rpc.Outcome Shape)
    (h : (assessRoute ctx (.reply c tie) a f now op created ttl copy).1.completion = some o) :
    ∃ p shape, (assessRoute ctx (.reply c tie) a f now op created ttl copy).1.verified = some p ∧
      o = UPProtocol.Wires.Rpc.outcome p shape none := by
  cases hd : callDue c now with
  | true => simp [assessRoute, transition, hd] at h
  | false =>
    cases hc : decideTenure c tie with
    | error why => simp [assessRoute, transition, hd, hc] at h
    | ok token =>
      simp only [assessRoute, transition, hd, hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact response_decision_verified _ o h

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

/-- Publication of an earlier refusal creates no charge and leaves the client as reported. -/
theorem publish_error_no_charge (route : String) (c : Option UPProtocol.Wires.Rpc.Client)
    (r : ProfileReport) (why : Refusal) (bad : r.outcome = .error why) :
    publishProfileValue route c r = (.ok none, c) := by
  simp [publishProfileValue, bad]

/-! ## Clocks on the reply path -/

/-- A failed call-clock read carries no frame charge, and publishing its report fabricates
none. -/
theorem clock_failure_uncharged (route : String) (c : Option UPProtocol.Wires.Rpc.Client) :
    (lateReport route .clockFailed).charge = none ∧
      publishProfileValue route c (lateReport route .clockFailed) = (.ok none, c) := by
  simp [lateReport, publishProfileValue]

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
    simp [arbitrateStep, callDue, UPProtocol.Wires.Rpc.step, UPProtocol.Wires.Rpc.refuse,
      UPProtocol.Wires.Rpc.claimed, token.pending, late, timely]

/-- A response from a nonmember that ties to a call which is not due stops at membership: the
gate trace is membership only, and the transition is the same whatever the operation outcome,
response age and matched TTL would have been, so the frame's time verdict is never consulted.
Only the call's own due state, which is settled before any tie, comes first. -/
theorem reply_nonmember_skips_time (ctx : ProfileContext) (c : UPProtocol.Wires.Rpc.Client)
    (tie : ResponseTie) (a : Agreement) (f : Frame) (now : Option Nat)
    (op op' : Unit → Bool) (created ttl created' ttl' : Option Nat) (copy : CopyObservation)
    (token : UPProtocol.Wires.Rpc.Claim c) (timely : callDue c now = false)
    (ok : decideTenure c tie = .ok token)
    (missing : member c.plan f.packet.sender = false) :
    let r := assessRoute ctx (.reply c tie) a f now op created ttl copy
    r.1.gates = [.membership] ∧ r.1.outcome = .error .membership ∧ r.2 = [] ∧
      r = assessRoute ctx (.reply c tie) a f now op' created' ttl' copy := by
  simp [assessRoute, transition, timely, ok, UPProtocol.Wires.Rpc.screen, missing,
    UPProtocol.Wires.Rpc.Screen.trace, profileReject]

/-! ## Custody and profile accounting -/

/-- Posting a charge never changes the lease store. -/
theorem post_leases (h : ProfileCustodyHistory) (frameId : FrameId) (p : Option Plan)
    (route : String)
    (c : ProfileCharge) : (h.post frameId p route c).leases = h.leases := by
  unfold ProfileCustodyHistory.post
  split <;> rfl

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
    | charge frameId p route c => rw [post_leases]; exact ih

/-- After release, every later custody history refuses reads through that key. -/
theorem custody_release_revokes_reads {m : Mode} {a : Agreement} {f : Frame}
    (h h' : ProfileCustodyHistory) (k : Key) (imm : Bool) (occupied : (h.leases k).isSome)
    (reach : CustodyReachable {h with leases := releaseInStore h.leases k imm} h')
    (v : View m a f) (name : List String) (i : Nat) :
    readInStore h'.leases v k name i = none :=
  revoked_unreadable _ v k name i
    (custody_revocation_persists _ _ k (release_revokes h.leases k imm occupied) reach)

/-- Posting a refused frame identity twice through the profile transition debits once. -/
theorem profile_charge_at_most_once (hist : ProfileCustodyHistory) (frameId : FrameId)
    (p : Option Plan) (route : String) (c : ProfileCharge) :
    (hist.post frameId p route c).post frameId p route c = hist.post frameId p route c := by
  unfold ProfileCustodyHistory.post
  split
  · rfl
  · rename_i fresh
    have : ({ hist with posted := ⟨frameId, p, c⟩ :: hist.posted } : ProfileCustodyHistory).charged
        frameId = true := by
      simp [ProfileCustodyHistory.charged]
    simp [this]

/-- A fresh, well-formed charge increments exactly its own bin of its plan and route by one. -/
theorem post_counts_exact (h : ProfileCustodyHistory) (c : ProfileCharge)
    (fresh : h.charged c.frame = false) (one : c.count = 1)
    (bin : c.counter = profileCounterFor c.cause) :
    (h.post c.frame c.plan c.route c).count c.plan c.route c.counter =
      h.count c.plan c.route c.counter + 1 := by
  simp [ProfileCustodyHistory.post, ProfileCustodyHistory.count, fresh, one, bin]

/-- Every other bin, plan or route is unchanged by posting. -/
theorem post_other_bins_preserved (h : ProfileCustodyHistory) (frameId : FrameId)
    (p q : Option Plan)
    (route route' : String) (c : ProfileCharge) (bin : ProfileCounter)
    (other : q ≠ p ∨ route' ≠ c.route ∨ bin ≠ c.counter) :
    (h.post frameId p route c).count q route' bin = h.count q route' bin := by
  unfold ProfileCustodyHistory.post
  split
  · rfl
  · simp only [ProfileCustodyHistory.count, List.filter_cons]
    rcases other with o | o | o
    · simp [Ne.symm o]
    · simp [Ne.symm o]
    · simp [Ne.symm o]

/-- A charge naming another route than the bound one changes nothing. -/
theorem post_wrong_route_ignored (h : ProfileCustodyHistory) (frameId : FrameId) (p : Option Plan)
    (route : String) (c : ProfileCharge) (wrong : c.route ≠ route) :
    h.post frameId p route c = h := by
  simp [ProfileCustodyHistory.post, wrong]

/-- An incorrect frame or plan cannot burn the deduplication token. -/
theorem wrong_target_ignored (h : ProfileCustodyHistory) (id : FrameId) (p : Option Plan)
    (c : ProfileCharge) (wrong : c.frame ≠ id ∨ c.plan ≠ p) :
    h.post id p c.route c = h := by
  rcases wrong with w | w <;> simp [ProfileCustodyHistory.post, w]

/-- A conflicting destination first, then two correct attempts, produce a single debit. -/
theorem wrong_then_correct (h : ProfileCustodyHistory) (q : Option Plan) (c : ProfileCharge)
    (wrong : c.plan ≠ q) (fresh : h.charged c.frame = false) (one : c.count = 1)
    (bin : c.counter = profileCounterFor c.cause) :
    let rejected := h.post c.frame q c.route c
    let posted := rejected.post c.frame c.plan c.route c
    (posted.post c.frame c.plan c.route c).count c.plan c.route c.counter =
      h.count c.plan c.route c.counter + 1 ∧ posted.count q c.route c.counter =
      h.count q c.route c.counter := by
  dsimp only
  rw [wrong_target_ignored _ _ _ _ (.inr wrong), profile_charge_at_most_once]
  exact ⟨post_counts_exact h c fresh one bin,
    post_other_bins_preserved _ _ _ _ _ _ _ _ (.inl (Ne.symm wrong))⟩

/-- Persistent revocation for the profile view's own key, on both return paths. -/
theorem image_release_revokes_reads {ctx : ProfileContext} {m : ProfileMode} {a : Agreement}
    (h h' : ProfileCustodyHistory) (v : ImageView ctx m a) (immediate : Bool)
    (occupied : (h.leases v.acquired.key).isSome)
    (reach : CustodyReachable
      {h with leases := releaseInStore h.leases v.acquired.key immediate} h')
    (name : List String) (i : Nat) : readImageIn h'.leases v name i = none :=
  released_image_unreadable _ v (custody_revocation_persists _ _ _
    (release_revokes h.leases v.acquired.key immediate occupied) reach) name i

/-- Every returned ingress receipt is a legal successor, so all figure bounds carry over. -/
theorem native_history (ctx : ProfileContext) (t : RustTable) (a : Agreement) (f : Frame)
    (now : Option Nat) (op : Unit → Bool) (created ttl : Option Nat) (copy : CopyObservation)
    (r : Replay.Receipt)
    (got : (transition ctx (.ingress t) a f now op created ttl copy).report.update = some r) :
    TableHistory r.table := by
  have input : (admitted ctx (.ingress t) a f copy).1.update = some r := by
    simp only [transition, UPProtocol.Wires.Rpc.screen] at got
    by_cases hm : member t.table.plan f.packet.sender = true <;>
      by_cases hop : op () = true <;> by_cases he : encodingExit a f.packet = .matched <;>
      simp_all [admitted, profileReject]
  rcases admitted_ingress_receipt ctx t a f copy with stop | sent
  · rw [stop] at input; contradiction
  rw [sent] at input
  simp only [Native.ingress, Id.run, pure, Pure.pure] at input
  repeat' first | contradiction | split at input
  all_goals cases input; exact TableHistory.step _ _ t.checked

/-- The complete enabled setup checks every capable port against the service, even if a
direct trust record and the port record disagree on the direction of shared state. -/
theorem setup_two_way_all_ports (ctx : ProfileContext) (a : Agreement) (h : Nat)
    (enabled : setupNativeProfile ctx a h = none) (both : twoWay ctx a = true) :
    ctx.serviceLevelKnown = true ∧ ctx.ports.readerLevel = ctx.ports.serviceLevel ∧
    ∀ w ∈ capableWriters ctx, w = some ctx.ports.serviceLevel := by
  have records : recordChecks ctx a h = none := by
    unfold setupNativeProfile at enabled
    split at enabled
    · split at enabled <;> contradiction
    · split at enabled
      · contradiction
      · assumption
  simp only [recordChecks] at records
  repeat' first | contradiction | split at records
  all_goals
    rename_i pass
    simpa [both, List.any_eq_true, not_or, and_assoc] using pass

/-- Bound the acquisition independently of payload storage. No sender can be projected if
either shared range was truncated, even with racing-safe reserved storage. -/
theorem truncated_no_projection (n : Nat) (c m : Span) (res race : Bool)
    (project : (src : MetadataSource) → {f : Frame // f.records = src})
    (bad : n < c.offset + c.size ∨ n < m.offset + m.size) :
    acquireShared n c m res race project = none := by
  have ne : ¬ (c.offset + c.size ≤ n ∧ m.offset + m.size ≤ n) := by omega
  unfold acquireShared acquireRecords
  split
  · rfl
  · rfl

/-- A valid acquisition never uses writer exclusion to decide copy-source access. -/
theorem copy_exclusion_independent (ctx : ProfileContext) (a : Agreement) (f : Frame)
    (d n : Nat) (res safe : Bool) (path : a.path = .copy d n res safe) :
    legalAccessOK ctx a {f with exclusive := false} =
      legalAccessOK ctx a {f with exclusive := true} := by
  simp [legalAccessOK, payloadContained, path]

/-- The successful receive itself witnesses the current lease and the exact image. -/
theorem receive_copy_installed (store : LeaseStore) (ctx : ProfileContext) (m : ProfileMode)
    (a : Agreement) (f : Frame) (now : Option Nat) (op : Unit → Bool)
    (created ttl : Option Nat) (copy : CopyObservation) (v : ImageView ctx m a)
    (ok : (receiveCopy store ctx m a f now op created ttl copy).2 = some v) :
    ∃ l, store v.acquired.key = some l ∧ l.owner = .held ∧ l.identity = v.acquired.key ∧
      l.path = a.path ∧ l.bytes = v.acquired.image ∧ l.layout = a.expected ∧
      l.headerLen = header m.core := by
  obtain ⟨_, x, _, hv⟩ := receive_copy_view store ctx m a f now op created ttl copy v ok
  have eq := (validate_image_checked store ctx m a x x.writer v hv).2.1
  rw [eq]
  unfold validateImage at hv
  split at hv
  · contradiction
  rename_i pass
  have live := (not_or.mp pass).2
  cases hs : store x.key with
  | none => simp [installed, hs] at live
  | some l =>
    refine ⟨l, rfl, ?_⟩
    simpa [installed, hs, and_assoc] using live

/-- On a call that is not due, a missing age decision cannot advance to protection, payload
access or completion. -/
theorem native_age_required (ctx : ProfileContext) (c : UPProtocol.Wires.Rpc.Client)
    (tie : ResponseTie) (a : Agreement) (f : Frame) (now : Option Nat) (op : Unit → Bool)
    (created ttl : Option Nat) (copy : CopyObservation) (token : UPProtocol.Wires.Rpc.Claim c)
    (timely : callDue c now = false)
    (ok : decideTenure c tie = .ok token) (mem : member c.plan f.packet.sender = true)
    (missing : UPProtocol.Wires.Rpc.Clocks.ageDecided ⟨now,created,ttl,op ()⟩ = false) :
    let t := transition ctx (.reply c tie) a f now op created ttl copy
    t.report.gates = [.membership,.time] ∧ t.trace = [] ∧ t.image = none ∧
      t.report.completion = none ∧ t.report.probes.wireInvocations = 0 := by
  have no : profileTime c.deadline ⟨now,created,ttl,op ()⟩ ≠ .onTime := by
    simp [profile_time_checked, missing]
  simp only [transition, timely, ok, UPProtocol.Wires.Rpc.screen, mem, Bool.not_false,
    beq_eq_false_iff_ne.mpr no,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  unfold lateReport
  split <;> simp [UPProtocol.Wires.Rpc.Screen.trace, responseDecision, profileReject,
    Except.toOption]

/-- Even if an empty Value's end fits, its address must be representable before the wire. -/
theorem judge_inner_limit (ctx : ProfileContext) (m : ProfileMode) (a : Agreement)
    (x : AdmittedExtent) (pkt : UPProtocol.Wires.Rpc.Packet) (bs : Bytes) (addr : Nat)
    (w : Option Writer) (carried : Bool) (val : x.branch bs = .value)
    (outside : ctx.addressLimit ≤ addr + offset a (header m.core)) :
    let r := judge ctx m a x pkt bs addr w carried
    r.outcome.isOk = false ∧ r.verified = none ∧ r.probes.wireInvocations = 0 ∧
      r.completion = none := by
  simp only [judge, val, outside, decide_true, Bool.or_true, Bool.true_or, ↓reduceIte]
  repeat' split
  all_goals exact ⟨rfl,rfl,rfl,rfl⟩

/-- An actual rejected response cannot yield a completion or a view of its private copy. -/
theorem refused_reply_no_exposure (store : LeaseStore) (ctx : ProfileContext)
    (c : UPProtocol.Wires.Rpc.Client) (tie : ResponseTie) (a : Agreement) (f : Frame)
    (now : Option Nat) (op : Unit → Bool) (created ttl : Option Nat) (copy : CopyObservation)
    (bad : ∀ shape,
      (transition ctx (.reply c tie) a f now op created ttl copy).report.outcome ≠ .ok shape) :
    let r := receiveCopy store ctx (.reply c tie) a f now op created ttl copy
    r.1.completion = none ∧ r.2 = none := by
  constructor
  · change (assessRoute ctx (.reply c tie) a f now op created ttl copy).1.completion = none
    cases hd : callDue c now with
    | true => simp [assessRoute, transition, hd]
    | false =>
      cases hc : decideTenure c tie with
      | error => simp [assessRoute, transition, hd, hc]
      | ok token =>
        simp only [transition, assessRoute, hd, hc, Bool.false_eq_true, ↓reduceIte] at bad ⊢
        unfold responseDecision
        split
        · rfl
        · rename_i _ _ accept _
          exact absurd accept (bad _)
        · rfl
  · cases hv : (receiveCopy store ctx (.reply c tie) a f now op created ttl copy).2 with
    | none => rfl
    | some v =>
      obtain ⟨_, x, hx, ok⟩ := receive_copy_view store ctx _ a f now op created ttl copy v hv
      have accepted := (validate_image_checked store ctx _ a x x.writer v ok).2.2.1
      have eq := (acquire_of_some ctx _ a f now op created ttl copy _ rfl x hx).2
      exact absurd (eq.symm.trans accepted) (bad _)

/-! ## Concrete witnesses -/

/-- Demonstration native type: one aligned 64-bit scalar. -/
private def demoIdent : Identity := ⟨"Demo", 8, 8, .scalar .u64 1 8, "abi", true⟩

/-- Demonstration agreement on an unprotected route with the given path. -/
private def demoAgr (p : Path) : Agreement :=
  ⟨"demo", demoIdent, demoIdent, 0xf0e2, none, 1, ⟨some 0xf0e2, []⟩, p, none, none⟩

/-- Demonstration profile context with the given reader, writer and service levels. -/
private def demoCtx (r : Nat) (w : Option Nat) (s : Nat) (known : Bool := true) :
    ProfileContext :=
  { record := ⟨profileName, 0xf0e2, none⟩, domain := .rustOnly,
    ports := ⟨r, w, s, some .oneWay, false⟩, addressLimit := 2^64,
    serviceLevelKnown := known, peerWriter := some ⟨demoIdent, 1, none⟩ }

-- W04/P02: reader B, writer B, QM service on one-way ports: effective writer QM, refused.
#guard setupNativeProfile (demoCtx 2 (some 2) 0) (demoAgr (.direct ⟨some 2, 2, false, 0⟩)) 0 ==
  some ⟨"demo", "Demo", .insufficientDirectWriter 2 0⟩
-- E05-03/B5: reader B, writer B, service A: refused.
#guard setupNativeProfile (demoCtx 2 (some 2) 1) (demoAgr (.direct ⟨some 2, 2, false, 1⟩)) 0 ==
  some ⟨"demo", "Demo", .insufficientDirectWriter 2 1⟩
-- An unknown port writer is not masked by a trust record that states a known level.
#guard setupNativeProfile (demoCtx 2 none 2) (demoAgr (.direct ⟨some 2, 2, false, 2⟩)) 0 ==
  some ⟨"demo", "Demo", .unknownDirectWriter 2⟩
-- An unknown service level is representable and makes the effective level unknown.
#guard setupNativeProfile (demoCtx 2 (some 2) 2 false)
    (demoAgr (.direct ⟨some 2, 2, false, 2⟩)) 0 ==
  some ⟨"demo", "Demo", .unknownDirectWriter 2⟩
-- A further capable writer below the reader lowers the effective level.
#guard setupNativeProfile { demoCtx 2 (some 2) 2 with otherWriters := [some 0] }
    (demoAgr (.direct ⟨some 2, 2, false, 2⟩)) 0 ==
  some ⟨"demo", "Demo", .insufficientDirectWriter 2 0⟩
-- Levels outside QM..D are refused.
#guard setupNativeProfile (demoCtx 7 (some 7) 7) (demoAgr (.direct ⟨some 7, 7, false, 7⟩)) 0 ==
  some ⟨"demo", "Demo", .levelUndeclared 7⟩
-- Consistent equal levels pass.
#guard setupNativeProfile (demoCtx 2 (some 2) 2) (demoAgr (.direct ⟨some 2, 2, false, 2⟩)) 0 ==
  none
-- A trust record that contradicts the port policy is refused.
#guard setupNativeProfile (demoCtx 2 (some 3) 3) (demoAgr (.direct ⟨some 2, 2, false, 2⟩)) 0 ==
  some ⟨"demo", "Demo", .trustInconsistent⟩

-- PRECHECK B07 / ODD-B-B14: one checked copy-route transition on an unprotected route with
-- definite 8-byte Values at destination 1024.
private def copyDemo : Agreement := demoAgr (.copy 1024 64 true true)
private def demoFrame (w : Option Writer) : Frame :=
  ⟨⟨List.replicate 8 0, ⟨"pub", 1, 1, 1, 1⟩, none, 0xf0e2, true⟩, 64, 64, w, 1, 8, true, .owned⟩
private def goodWriter : Option Writer := some ⟨demoIdent, 1, none⟩
-- Valid receive: one identifier and one extent comparison, one writer comparison (on acquired
-- metadata), one private pass and check 1, one wire invocation and one Value payload copy.
#guard (assessCopy (demoCtx 2 (some 2) 2) .plain copyDemo (demoFrame goodWriter)).2 == [8]
#guard (assessCopy (demoCtx 2 (some 2) 2) .plain copyDemo (demoFrame goodWriter)).1.probes ==
  { encodingComparisons := 1, extentComparisons := 1, privateAccessChecks := 1,
    writerComparisons := 1, peerComparisons := 1, wireInvocations := 1, valuePayloadCopies := 1,
    payloadCopies := 1 }
private def demoLease :=
  (borrow .plain copyDemo (demoFrame goodWriter) .idle).loan.map Prod.snd
private def demoStore : LeaseStore :=
  demoLease.elim (fun _ => none) (installLease (fun _ => none))
private def demoView (store : LeaseStore) :=
  (receiveCopy store (demoCtx 2 (some 2) 2) .plain copyDemo (demoFrame goodWriter) none
    (fun _ => true)).2
#guard ((demoView demoStore).bind fun v => readImageIn demoStore v [] 0) == some ⟨.u64, 0⟩
#guard (demoView (fun _ => none)).isNone
#guard [true,false].all fun imm =>
  demoLease.any fun l => (demoView demoStore).any fun v =>
    let next := installLease (releaseInStore demoStore v.acquired.key imm) l
    (readImageIn next v [] 0).isNone && (demoView next).isNone
-- Missing writer: refused before any copy, no view, no acquisition, one writer comparison.
#guard match (assessCopy (demoCtx 2 (some 2) 2) .plain copyDemo (demoFrame none)).1.outcome with
  | .error .writer => true
  | _ => false
#guard (assessCopy (demoCtx 2 (some 2) 2) .plain copyDemo (demoFrame none)).2 == []
#guard (assessCopy (demoCtx 2 (some 2) 2) .plain copyDemo (demoFrame none)).1.probes ==
  { encodingComparisons := 1, extentComparisons := 1, writerComparisons := 1 }
#guard (receiveCopy demoStore (demoCtx 2 (some 2) 2) .plain copyDemo (demoFrame none) none
  (fun _ => true)).2.isNone
#guard (acquireCopy (demoCtx 2 (some 2) 2) .plain copyDemo (demoFrame none)).isNone
-- Wrong writer generation: the same pre-copy refusal.
#guard (assessCopy (demoCtx 2 (some 2) 2) .plain copyDemo
  (demoFrame (some ⟨demoIdent, 2, none⟩))).2 == []

-- Disagreement or an incomplete direction declaration cannot hide a secondary writer.
private def ports (dir : Option SharedState) (level : Option Nat) : ProfileContext :=
  {demoCtx 1 (some 1) 1 with ports.direction := dir, otherWriters := [level]}
private def trust (bilat : Bool) := demoAgr (.direct ⟨some 1,1,bilat,1⟩)
#guard (setupNativeProfile (ports (some .oneWay) (some 2)) (trust true) 0).map (·.cause) ==
  some (.twoWayPortLevel 1 (some 1) 1)
#guard (setupNativeProfile (ports none (some 2)) (trust false) 0).isSome
#guard (setupNativeProfile (ports none none) (trust false) 0).isSome
#guard (setupNativeProfile (ports none (some 1)) (trust true) 0).isNone
#guard (setupNativeProfile (ports (some .oneWay) (some 2)) (trust false) 0).isNone

private def racingFrame (src : MetadataSource) : Frame :=
  {demoFrame goodWriter with exclusive := false, records := src}
private def sharedAt (limit : Nat) (safe : Bool) :=
  acquireShared limit ⟨0,4⟩ ⟨4,12⟩ true safe fun src => ⟨racingFrame src,rfl⟩
#guard (sharedAt 15 true).isNone && (sharedAt 16 false).isNone
#guard (sharedAt 24 true).any fun f =>
  let ctx := demoCtx 2 (some 1) 2
  let r := assessCopy ctx .plain copyDemo f
  r.2 == [8] && r.1.probes.payloadCopies == 1 && r.1.probes.peerComparisons == 1 &&
    r.1.verified == some f.packet &&
    !(legalAccessOK ctx (trust false) f)
#guard (sharedAt 24 true).any fun f =>
  let ctx := demoCtx 2 (some 1) 2
  let mismatch := some ({identity := {demoIdent with abi := "other"}, generation := 1} : Writer)
  let before := assessCopy ctx .plain copyDemo {f with writer := mismatch}
  let after := assessCopy {ctx with peerWriter := mismatch} .plain copyDemo f
  before.2 == [] && before.1.charge.map (·.counter) == some .nativeAgreement &&
    after.2 == [8] && after.1.probes.wireInvocations == 0 && after.1.verified.isNone &&
    after.1.charge.map (·.counter) == some .nativeAgreement

-- The 16-byte prefix contains only records. Both 16 and 47 truncate the 32-byte payload.
namespace Enclosing
private def layout : Identity := ⟨"vec",32,1,.scalar .u8 32 32,"abi",true⟩
private def agreement : Agreement :=
  ⟨"upward",layout,layout,0xf0e2,none,1,⟨some 0xf0e2,[]⟩,.copy 1024 32 true true,none,none⟩
private def ctx : ProfileContext :=
  {demoCtx 2 (some 1) 2 with addressLimit := 4096, peerWriter := some ⟨layout,1,none⟩}
private def onShared (src : MetadataSource) : Frame :=
  ⟨⟨List.replicate 32 42,⟨"pub",1,1,1,0x8001⟩,none,0xf0e2,true⟩,
   64,32,ctx.peerWriter,1,32,false,src⟩
private def frameAt (n : Nat) :=
  acquireShared n ⟨0,4⟩ ⟨4,12⟩ true true (fun src => ⟨onShared src,rfl⟩)
private def check (n : Nat) (offset : Option Nat) (accept : Bool) : Bool :=
  (frameAt n).any fun f =>
    (borrow .plain agreement f .idle).loan.any fun l =>
      let store := installLease (fun _ => none) l.2
      let cfg := {ctx with sharedPayloadOffset := offset}
      let t := transition cfg .plain agreement f none (fun _ => true)
      let v := (receiveCopy store cfg .plain agreement f none (fun _ => true)).2
      if accept then
        t.report.outcome.isOk && t.report.probes.payloadCopies == 1 && t.trace == [32] &&
        t.report.verified == some f.packet &&
        v.any fun w => readImageIn store w [] 0 == some ⟨.u8,42⟩
      else
        t.report.charge.map (·.cause) == some .storage && t.report.probes.payloadCopies == 0 &&
        t.report.probes.wireInvocations == 0 && t.report.verified.isNone && t.image.isNone &&
        t.trace.isEmpty && v.isNone

#guard (frameAt 15).isNone
#guard check 16 none false
#guard check 47 none false && check 48 none true
#guard check 48 (some 17) false && check 49 (some 17) true
#guard check 48 (some 0) false && check 48 (some (2^64 - 1)) false

/-- The original 16-byte counterexample yields zero copies, wire calls and views. -/
theorem short_enclosing_refused : check 16 none false = true := by decide +kernel

/-- An exact fit supports a single copy and a lease-checked read of byte 42. -/
theorem exact_enclosing_read : check 48 none true = true := by decide +kernel
end Enclosing

private def svc (n : Nat) : RawSource := ⟨"srv",1,1,1,n⟩
private def planFor (n : Nat) : Plan :=
  let k : RouteKey := ⟨.response,n,none,.explicitNone⟩
  ⟨k,[⟨"svc",svc n,k,.unconfigured⟩],.unconfigured⟩
private def call : UPProtocol.Wires.Rpc.Client :=
  {tenure := ⟨1,9,1⟩, plan := planFor 1, clientID := 42, sent := ⟨0,10⟩, deadline := 100}
private def tie : ResponseTie := ⟨call.tenure,true,true⟩
private def mode := ProfileMode.reply call tie
private def emptyId (align : Nat) : Identity := ⟨"empty",0,align,.empty,"abi",true⟩
private def contextAt (align : Nat) : ProfileContext :=
  {demoCtx 1 (some 1) 1 with addressLimit := 256, peerWriter := some ⟨emptyId align,1,none⟩}
private def direct : Path := .direct ⟨some 1,1,false,1⟩
private def agreed (align : Nat) (path : Path) : Agreement :=
  let i := emptyId align
  {demoAgr path with expected := i, built := i, release := some ⟨i,0xf0e2,[],"e2e-native-v1"⟩}
private def replyFrame (align base : Nat) (control := false) : Frame :=
  let a := agreed align direct
  let id := (deriveID call.plan.key (svc 1)).getD 0
  let r : Reply := if control then ⟨id,42,call.sent,3,.aborted,2⟩ else ⟨id,42,call.sent,0,.ok,0⟩
  let bs := (Native.emitReply a r (if control then none else some [])).toOption.getD []
  let pkt := UPProtocol.Wires.Rpc.Packet.mk bs (svc 1) (some (if control then 10 else 0))
    0xf0e2 true
  ⟨pkt,base,bs.length,if control then none else (contextAt align).peerWriter,3,bs.length,true,
    .owned⟩
private def accessAt (align base : Nat) (path : Path) :=
  assessProfile (contextAt align) mode (agreed align path) (replyFrame align base)
    (some 99) (fun _ => true) (some 98) (some 10)
private def denied (align base : Nat) (path : Path) : Bool :=
  let r := accessAt align base path
  r.charge.map (·.cause) == some .storage && r.probes.wireInvocations == 0 &&
    r.completion.isNone && r.verified.isNone
#guard denied 16 208 direct && denied 64 192 direct && denied 16 0 direct
#guard denied 16 64 (.copy 208 48 true true) && denied 64 64 (.copy 192 64 true true)
#guard (accessAt 16 192 direct).completion == some (.value .responseValue)
#guard (accessAt 16 64 (.copy 192 48 true true)).completion == some (.value .responseValue)
#guard !(legalAccessOK (contextAt 16) (agreed 16 direct)
  {replyFrame 16 256 with packet.bytes := [],capacity := 0})
#guard pathChecks (contextAt 16) (agreed 16 (.copy 256 0 true true)) 0 ==
  some (.addressRange 256)
private def tiePath := agreed 16 (.copy 208 48 true true)
#guard (receiveCopy demoStore (contextAt 16) mode tiePath (replyFrame 16 64)
    (some 99) (fun _ => true) (some 98) (some 10)).2.isNone
#guard
  let r := assessProfile {contextAt 16 with peerWriter := none} mode tiePath
    (replyFrame 16 64 true) (some 99) (fun _ => true) none (some 0)
  r.probes.peerComparisons == 0 && r.probes.payloadCopies == 1 &&
    r.completion == some (.advisory 2)
#guard
  let r := assessProfile {contextAt 16 with peerWriter := none} mode tiePath
    (replyFrame 16 64) (some 99) (fun _ => true) none (some 0)
  r.probes.peerComparisons == 1 && r.probes.payloadCopies == 1 &&
    r.charge.map (·.counter) == some .nativeAgreement && r.probes.wireInvocations == 0 &&
    r.completion.isNone

private def timed (c : UPProtocol.Wires.Rpc.Client) (created ttl : Option Nat) :=
  assessProfile (contextAt 16) (.reply c tie) (agreed 16 direct) (replyFrame 16 64)
    (some 99) (fun _ => true) created ttl
#guard [(some 88,some 10),(none,some 10),(some 88,none),(none,none)].all fun age =>
  let r := timed call age.1 age.2
  r.gates == [.membership,.time] && r.client.any (·.call.openCall) &&
    r.completion.isNone && r.probes.wireInvocations == 0
#guard (timed call none (some 0)).completion == some (.value .responseValue)
#guard (timed {call with deadline := 98} none none).client.any (!·.call.openCall)
#guard [{call with openCall := false},{call with tenure := ⟨1,10,2⟩}].all fun c =>
  let r := timed c none none
  r.tieDebit == some .late && r.charge.isNone && r.gates.isEmpty && r.completion.isNone

-- Post a genuine native shape refusal to a different, also valid plan first.
private def actualCharge : Option ProfileCharge :=
  let f := replyFrame 16 64
  let t := transition (contextAt 16) mode tiePath f (some 99) (fun _ => true)
    (some 98) (some 10)
  transitionCharge (contextAt 16) mode tiePath f (some 99) (fun _ => true)
    (some 98) (some 10) .stable t rfl
#guard (validate (planFor 1)).isOk && (validate (planFor 2)).isOk && actualCharge.any fun c =>
  let other := some (planFor 2)
  let origin := some (planFor 1)
  let h := ({} : ProfileCustodyHistory).post c.frame other c.route c
  let d := (h.post c.frame origin c.route c).post c.frame origin c.route c
  !h.charged c.frame && d.count origin c.route .nativeShape == 1 &&
    d.count other c.route .nativeShape == 0 && d.posted.length == 1

end UPProtocol.Profile.Wires.Native
