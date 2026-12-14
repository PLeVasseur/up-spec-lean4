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
* zero shared reads before admission, at most one bounded copy pass, one extent comparison
  whose classification agrees with the neutral selector (`extent_select_agrees`), a definite
  Value's writer identity refused before any copy, a distinct post-copy unstable-access refusal,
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
theorem precheck_preserves_setup_cause (ctx : ProfileContext) (m : Mode) (a : Agreement)
    (f : Frame) (iss : ProfileSetupIssue)
    (hSetup : setupNativeProfile ctx a (header m) = some iss) :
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
theorem writer_precedes_alignment (ctx : ProfileContext) (m : Mode) (a : Agreement)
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
  simp [assessCopy, assessRoute, transition, admitFrame, precheck, admissionExit, header, hSetup,
    hEnc, hAcc, hPres, encodingExit, admittedExtent, hBadLen, profileReject, profileCounterFor]

/-- Exit 4: an absent payload on the unprotected route leaves before any identifier
comparison, refused once as a missing payload, with no copy. -/
theorem plain_absent_payload_exit (ctx : ProfileContext) (a : Agreement) (f : Frame)
    (hSetup : setupNativeProfile ctx a 0 = none) (absent : f.packet.present = false) :
    let r := assessCopy ctx .plain a f none (fun _ => true)
    r.1.outcome = .error .missingPayload ∧ r.2 = [] ∧ r.1.probes.encodingComparisons = 0 := by
  simp [assessCopy, assessRoute, transition, admitFrame, precheck, admissionExit, header, hSetup,
    absent, encodingExit, profileReject]

/-- Exit 6: an undeclared identifier on the unprotected route is compared once and refused
under the mismatch cause, with no extent comparison and no copy. -/
theorem plain_mismatch_exit (ctx : ProfileContext) (a : Agreement) (f : Frame)
    (hSetup : setupNativeProfile ctx a 0 = none) (hPres : f.packet.present = true)
    (bad : f.packet.encoding ≠ a.encoding) :
    let r := assessCopy ctx .plain a f none (fun _ => true)
    r.1.outcome = .error .encoding ∧ r.2 = [] ∧
      r.1.probes = { encodingComparisons := 1 } := by
  simp [assessCopy, assessRoute, transition, admitFrame, precheck, admissionExit, header, hSetup,
    hPres, bad, encodingExit, profileReject]

/-- A protected route carries the protection gate's identifier verdict: admission makes no
second identifier comparison, and compares the extent exactly once. -/
theorem protected_verdict_carried (m : Mode) (prot : header m ≠ 0) :
    (admissionProbes m).encodingComparisons = 0 ∧ (admissionProbes m).extentComparisons = 1 := by
  simp [admissionProbes, prot]

/-- Exit 2: on a protected ingress route another identifier or an absent payload is refused as
unprotected traffic by the protection gate, before any copy. -/
theorem protected_other_identifier_unprotected (ctx : ProfileContext) (t : Replay.Table)
    (a : Agreement) (f : Frame) (now : Option Nat) (op : Unit → Bool)
    (created ttl : Option Nat) (copy : CopyObservation)
    (mem : member t.plan f.packet.sender = true) (timely : op () = true)
    (other : encodingExit a f.packet ≠ .matched) :
    let r := assessRoute ctx (.ingress t) a f now op created ttl copy
    r.1.outcome = .error .unprotected ∧ r.2 = [] := by
  simp [assessRoute, transition, UPProtocol.Wires.Rpc.screen, mem, timely, other, profileReject]

/-! ## Receipt preservation -/

/-- The wire stage keeps its evidence argument on every outcome. -/
theorem wire_stage_evidence (m : Mode) (a : Agreement) (pkt : UPProtocol.Wires.Rpc.Packet)
    (ev : ValueEvidence) (route : String) : (wireStage m a pkt ev route).evidence = ev := by
  unfold wireStage
  split
  · rfl
  all_goals (dsimp only; split <;> rfl)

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
    (x : AdmittedExtent) (c : UPProtocol.Wires.Rpc.Packet) (bs : Bytes) (addr : Nat)
    (w : Option Writer) (carried : Bool := false) :
    (judge ctx (.ingress t) a x c bs addr w carried).update = none ∨
      (judge ctx (.ingress t) a x c bs addr w carried).update =
        (Native.ingress t a {c with bytes := bs}).update := by
  unfold judge
  repeat' (first
    | exact .inl rfl
    | exact .inr (wire_stage_keeps_receipt _ _ _ _ _)
    | (dsimp only; split)
    | split)

/-- The copy-route body either refuses at check 1 (no receipt) or keeps the judgement's
receipt. -/
theorem admit_copy_ingress_receipt (ctx : ProfileContext) (t : Replay.Table) (a : Agreement)
    (x : AdmittedExtent) (c : UPProtocol.Wires.Rpc.Packet) (bs : Bytes) (dest : Nat)
    (w : Option Writer) (copy : CopyObservation) (n : Nat) (carried : Bool := false) :
    (admitCopy ctx (.ingress t) a x c bs dest w copy n carried).update = none ∨
      (admitCopy ctx (.ingress t) a x c bs dest w copy n carried).update =
        (Native.ingress t a {c with bytes := bs}).update := by
  unfold admitCopy
  split
  · exact .inl rfl
  · rw [gate_update]; exact judge_ingress_receipt ctx t a x c bs dest w carried

/-- Every pre-acquisition refusal carries no replay receipt. -/
theorem precheck_no_receipt (ctx : ProfileContext) (m : Mode) (a : Agreement) (f : Frame)
    (r : ProfileReport) (h : precheck ctx m a f = .error r) : r.update = none := by
  unfold precheck at h
  repeat' split at h
  all_goals (cases h; try rfl)

/-- On both paths, a profile ingress admission either refuses before any replay transaction or
carries exactly the neutral ingress receipt for the frame's bytes, so a late, stale, duplicate
or contended refusal keeps the committed slot update. -/
theorem admitted_ingress_receipt (ctx : ProfileContext) (t : Replay.Table) (a : Agreement)
    (f : Frame) (copy : CopyObservation) :
    (admitted ctx (.ingress t) a f copy).1.update = none ∨
      (admitted ctx (.ingress t) a f copy).1.update =
        (Native.ingress t a f.packet).update := by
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
theorem precheck_refuses (ctx : ProfileContext) (m : Mode) (a : Agreement) (f : Frame)
    (r : ProfileReport) (h : precheck ctx m a f = .error r) : ∃ why, r.outcome = .error why := by
  unfold precheck at h
  repeat' split at h
  all_goals (cases h; try exact ⟨_, rfl⟩)

/-- A pre-acquisition pass carries the classification of the one extent comparison. -/
theorem precheck_extent (ctx : ProfileContext) (m : Mode) (a : Agreement) (f : Frame)
    (x : AdmittedExtent) (ok : precheck ctx m a f = .ok x) :
    admittedExtent m a f.packet.bytes.length = some x := by
  unfold precheck at ok
  repeat' split at ok
  all_goals (cases ok; try assumption)

/-- A pre-acquisition pass implies legal, non-null access. -/
theorem precheck_access (ctx : ProfileContext) (m : Mode) (a : Agreement) (f : Frame)
    (x : AdmittedExtent) (ok : precheck ctx m a f = .ok x) : legalAccessOK ctx a f = true := by
  unfold precheck at ok
  repeat' split at ok
  all_goals (cases ok; try simp_all)

/-- `req~wire-native-copy-route-identity-validation-before-exposure~3`: a carried definite-Value
classification certifies that the writer layout, ABI and generation comparison already passed on
acquired metadata, before any copy. -/
theorem precheck_value_writer (ctx : ProfileContext) (m : Mode) (a : Agreement) (f : Frame)
    (ok : precheck ctx m a f = .ok .value) : f.writer.any (matchesWriter a) = true := by
  unfold precheck at ok
  repeat' split at ok
  all_goals (cases ok; try simp_all)

/-- PRECHECK B07: a definite Value with refused writer identity is refused by the
pre-acquisition admission itself, with one writer comparison and no check-1 or copy probes. -/
theorem precheck_value_writer_refused (ctx : ProfileContext) (m : Mode) (a : Agreement)
    (f : Frame) (hSetup : setupNativeProfile ctx a (header m) = none)
    (hExit : admissionExit m a f.packet = .matched) (hAcc : legalAccessOK ctx a f = true)
    (hX : admittedExtent m a f.packet.bytes.length = some .value)
    (hW : f.writer.any (matchesWriter a) = false) :
    ∃ r, precheck ctx m a f = .error r ∧ r.outcome = .error .writer ∧
      r.charge = some ⟨a.route, .writer, .nativeAgreement, 1, .deferred⟩ ∧
      r.probes.writerComparisons = 1 ∧ r.probes.privateAccessChecks = 0 ∧
      r.probes.valuePayloadCopies = 0 := by
  simp [precheck, hSetup, hExit, hAcc, hX, hW, profileReject, profileCounterFor]

/-- A pre-acquisition refusal reads no shared payload byte. -/
theorem precheck_zero_reads (ctx : ProfileContext) (m : Mode) (a : Agreement) (f : Frame)
    (copy : CopyObservation) (r : ProfileReport) (fail : precheck ctx m a f = .error r) :
    admitted ctx m a f copy = (r, []) ∧ (admitFrame ctx m a f copy).image = none := by
  simp [admitted, admitFrame, fail]

/-- A known extent outside the admitted set is refused before any copy, reading nothing. -/
theorem extent_zero_reads (ctx : ProfileContext) (m : Mode) (a : Agreement) (f : Frame)
    (copy : CopyObservation) (hSetup : setupNativeProfile ctx a (header m) = none)
    (hExit : header m = 0 → encodingExit a f.packet = .matched)
    (hAcc : legalAccessOK ctx a f = true)
    (bad : admittedExtent m a f.packet.bytes.length = none) :
    (admitted ctx m a f copy).2 = [] ∧ (admitted ctx m a f copy).1.outcome = .error .length := by
  have he := hExit
  simp only [admitted, admitFrame, precheck, hSetup]
  by_cases h0 : header m = 0
  · simp [admissionExit, h0, he h0, hAcc, bad, profileReject]
  · simp [admissionExit, h0, hAcc, bad, profileReject]

/-- At most one copy pass ever reads the shared source. -/
theorem admitted_reads_at_most_one (ctx : ProfileContext) (m : Mode) (a : Agreement)
    (f : Frame) (copy : CopyObservation) : (admitted ctx m a f copy).2.length ≤ 1 := by
  unfold admitted admitFrame
  split
  · simp
  · split <;> simp

/-- On an admitted copy route the single pass reads the whole frame, bounded by the reserved
capacity, and its image is exactly the source's admitted bytes. -/
theorem copy_single_pass (ctx : ProfileContext) (m : Mode) (a : Agreement) (f : Frame)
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
theorem direct_no_copy (ctx : ProfileContext) (m : Mode) (a : Agreement) (f : Frame)
    (copy : CopyObservation) (t : Trust) (path : a.path = .direct t) :
    (admitted ctx m a f copy).2 = [] ∧ (admitFrame ctx m a f copy).image = none := by
  unfold admitted admitFrame
  split
  · exact ⟨rfl, rfl⟩
  · simp [path]

/-- A copy pass happens only after a pre-acquisition pass on a copy path. -/
theorem admitted_reads_ne_nil (ctx : ProfileContext) (m : Mode) (a : Agreement) (f : Frame)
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
theorem admit_image (ctx : ProfileContext) (m : Mode) (a : Agreement) (f : Frame)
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
theorem unstable_copy_refused (ctx : ProfileContext) (m : Mode) (a : Agreement) (f : Frame)
    (dest cap : Nat) (res st : Bool) (path : a.path = .copy dest cap res st) (x : AdmittedExtent)
    (ok : precheck ctx m a f = .ok x) :
    let r := admitted ctx m a f .unstable
    r.1.outcome = .error .storage ∧ r.2 = [f.packet.bytes.length] ∧
      r.1.probes.privateAccessChecks = 1 ∧
      r.1.charge = some ⟨a.route, .storage, .nativeShape, 1, .deferred⟩ := by
  simp [admitted, admitFrame, ok, path, admitCopy, privateAccessOK, profileReject,
    profileCounterFor, mergeProbes]

/-- `assessCopy` and `assessProfile` are the same transition. -/
theorem assess_copy_is_assess_profile (ctx : ProfileContext) (m : Mode) (a : Agreement)
    (f : Frame) (now : Option Nat) (op : Unit → Bool) (created ttl : Option Nat)
    (copy : CopyObservation) :
    (assessCopy ctx m a f now op created ttl copy).1 =
      assessProfile ctx m a f now op created ttl copy :=
  rfl

/-- A failed tie reads no payload and leaves the call unchanged. -/
theorem failed_tie_zero_reads (ctx : ProfileContext) (c : UPProtocol.Wires.Rpc.Client)
    (tie : UPProtocol.Wires.Rpc.Tenure) (a : Agreement) (f : Frame) (now : Option Nat)
    (op : Unit → Bool) (created ttl : Option Nat) (copy : CopyObservation)
    (bad : UPProtocol.Wires.Rpc.correlate c tie = none) :
    let r := assessCopy ctx (.reply c tie) a f now op created ttl copy
    r.2 = [] ∧ r.1.outcome = .error .tie ∧ r.1.client = some {call := c} := by
  simp [assessCopy, assessRoute, transition, bad, profileReject]

/-- The transition makes its copy pass, holds its image and reaches its verdict exactly as
admission did, whenever it holds an image or made a pass: every common gate let the frame
through. -/
theorem transition_from_admit (ctx : ProfileContext) (m : Mode) (a : Agreement) (f : Frame)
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
    by_cases hm : member t.plan f.packet.sender = true <;>
    by_cases ht : op () = true <;>
    by_cases hp : encodingExit a f.packet = .matched <;>
    simp_all [transition, UPProtocol.Wires.Rpc.screen, profileReject]
  | reply c tie =>
    cases hc : UPProtocol.Wires.Rpc.correlate c tie with
    | none => simp [transition, hc] at h
    | some token =>
      by_cases hm : member c.plan f.packet.sender = true <;>
      cases hv : UPProtocol.Wires.Rpc.timeVerdict c.deadline ⟨now, created, ttl, op ()⟩ <;>
      by_cases hp : encodingExit a f.packet = .matched <;>
      simp_all [transition, UPProtocol.Wires.Rpc.screen, profileReject, lateReport]

/-- A copy pass of the full transition happens only when every common gate let the frame
through to admission: the reads and the verdict are then exactly admission's. -/
theorem assess_reads_checked (ctx : ProfileContext) (m : Mode) (a : Agreement) (f : Frame)
    (now : Option Nat) (op : Unit → Bool) (created ttl : Option Nat) (copy : CopyObservation)
    (h : (assessRoute ctx m a f now op created ttl copy).2 ≠ []) :
    (assessRoute ctx m a f now op created ttl copy).2 = (admitted ctx m a f copy).2 ∧
    (assessRoute ctx m a f now op created ttl copy).1.outcome =
      (admitted ctx m a f copy).1.outcome := by
  obtain ⟨h1, _, h3⟩ := transition_from_admit ctx m a f now op created ttl copy (.inl h)
  exact ⟨h1, h3⟩

/-- An acquisition projected from a transition record holds exactly that record's image and
verdict. -/
theorem acquire_of_some (ctx : ProfileContext) (m : Mode) (a : Agreement) (f : Frame)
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
theorem acquire_of_none (ctx : ProfileContext) (m : Mode) (a : Agreement) (f : Frame)
    (now : Option Nat) (op : Unit → Bool) (created ttl : Option Nat) (copy : CopyObservation)
    (t : Transition) (ht : transition ctx m a f now op created ttl copy = t)
    (hi : t.image = none) : acquireOf ctx m a f now op created ttl copy t ht = none := by
  cases h : acquireOf ctx m a f now op created ttl copy t ht with
  | none => rfl
  | some x =>
    have := (acquire_of_some ctx m a f now op created ttl copy t ht x h).1
    rw [hi] at this; cases this

/-- A wrong tenure or a closed call is never acquired: no image of such a frame exists. -/
theorem failed_tie_not_acquired (ctx : ProfileContext) (c : UPProtocol.Wires.Rpc.Client)
    (tie : UPProtocol.Wires.Rpc.Tenure) (a : Agreement) (f : Frame) (now : Option Nat)
    (op : Unit → Bool) (created ttl : Option Nat) (copy : CopyObservation)
    (bad : UPProtocol.Wires.Rpc.correlate c tie = none) :
    acquireCopy ctx (.reply c tie) a f now op created ttl copy = none :=
  acquire_of_none _ _ _ _ _ _ _ _ _ _ _ (by simp [transition, bad])

/-- `receiveCopy_trace_exact` (PRECHECK B07, ODD-B-B14): on the public transition, a frame
refused by the pre-acquisition admission (including a definite Value whose writer identity is
missing or wrong) makes no copy pass, holds no image and yields no view, and `receiveCopy`
reports exactly the one transition's report. -/
theorem receive_copy_trace_exact (ctx : ProfileContext) (m : Mode) (a : Agreement) (f : Frame)
    (now : Option Nat) (op : Unit → Bool) (created ttl : Option Nat) (copy : CopyObservation)
    (r : ProfileReport) (fail : precheck ctx m a f = .error r) :
    (assessRoute ctx m a f now op created ttl copy).2 = [] ∧
      (transition ctx m a f now op created ttl copy).image = none ∧
      acquireCopy ctx m a f now op created ttl copy = none ∧
      (receiveCopy ctx m a f now op created ttl copy).2 = none ∧
      (receiveCopy ctx m a f now op created ttl copy).1 =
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

/-! ## Probes of one copy-route admission -/

/-- `admit_copy_probes` (ODD-B-B14): an admitted copy-route frame makes exactly one shared-source
pass, one extent comparison, one identifier comparison when the route is unprotected (none on a
protected route, which carries the protection gate's verdict), one check-1 evaluation, and logs
the pass as header staging on an equal-extent response or as one Value payload copy on a
definite Value. -/
theorem admit_copy_probes (ctx : ProfileContext) (m : Mode) (a : Agreement) (f : Frame)
    (copy : CopyObservation) (dest cap : Nat) (res st : Bool)
    (path : a.path = .copy dest cap res st) (x : AdmittedExtent)
    (ok : precheck ctx m a f = .ok x) :
    let p := (admitFrame ctx m a f copy).report.probes
    (admitFrame ctx m a f copy).trace = [f.packet.bytes.length] ∧
      p.encodingComparisons = (if header m = 0 then 1 else 0) ∧ p.extentComparisons = 1 ∧
      p.privateAccessChecks = 1 ∧ p.headerStaging = (if x = .tie then 1 else 0) ∧
      p.valuePayloadCopies = (if x = .value then 1 else 0) := by
  cases x <;> simp [admitFrame, ok, path, mergeProbes, admissionProbes]

/-- A header-only judgement makes no writer comparison. -/
theorem judge_header_no_writer_probe (ctx : ProfileContext) (m : Mode) (a : Agreement)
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
theorem admit_header_no_writer_probe (ctx : ProfileContext) (m : Mode) (a : Agreement)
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
theorem admit_tie_identity_refused (ctx : ProfileContext) (m : Mode) (a : Agreement) (f : Frame)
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
theorem acquired_is_transition (ctx : ProfileContext) (m : Mode) (a : Agreement)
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
theorem validate_image_checked (ctx : ProfileContext) (m : Mode) (a : Agreement)
    (x : Acquired ctx m a) (w : Option Writer) (v : ImageView ctx m a)
    (ok : validateImage ctx m a x w = some v) :
    w = x.writer ∧ v.acquired = x ∧ x.verdict = .ok v.shape ∧ v.shape.value = true := by
  unfold validateImage at ok
  split at ok
  · simp at ok
  · rename_i hw
    split at ok
    · simp at ok
    · rename_i shape h
      split at ok
      · cases ok; exact ⟨by simpa using hw, rfl, h, by assumption⟩
      · simp at ok

/-- Every typed read rests on the full transition that admitted the frame on the same profile
context, mode (tenure or replay table) and agreement, made its copy pass and accepted it as
this Value, under the frame's own writer. Nothing was judged a second time. -/
theorem view_from_accepted_transition (ctx : ProfileContext) (m : Mode) (a : Agreement)
    (x : Acquired ctx m a) (w : Option Writer) (v : ImageView ctx m a)
    (ok : validateImage ctx m a x w = some v) :
    ∃ (f : Frame) (now : Option Nat) (op : Unit → Bool) (created ttl : Option Nat),
      (transition ctx m a f now op created ttl x.copy).trace = [f.packet.bytes.length] ∧
      (transition ctx m a f now op created ttl x.copy).report.outcome = .ok v.shape ∧
      w = f.writer := by
  obtain ⟨hw, _, hchk, _⟩ := validate_image_checked ctx m a x w v ok
  obtain ⟨f, now, op, created, ttl, _, hr, hout, _, hfw, _⟩ := acquired_is_transition ctx m a x
  exact ⟨f, now, op, created, ttl, hr, hout.trans hchk, hw.trans hfw⟩

/-- Replacement writer evidence yields no view. -/
theorem replacement_writer_no_view (ctx : ProfileContext) (m : Mode) (a : Agreement)
    (x : Acquired ctx m a) (w : Option Writer) (other : w ≠ x.writer) :
    validateImage ctx m a x w = none := by
  simp [validateImage, other]

/-- A refused transition (for example a corrupted CRC) yields no view and hence no typed read. -/
theorem refused_image_no_view (ctx : ProfileContext) (m : Mode) (a : Agreement)
    (x : Acquired ctx m a) (why : Refusal) (bad : x.verdict = .error why) :
    validateImage ctx m a x x.writer = none := by
  unfold validateImage
  simp only [ne_eq, not_true_eq_false, ↓reduceIte]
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
theorem judge_writer_checked (ctx : ProfileContext) (m : Mode) (a : Agreement)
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
theorem admit_value_writer (ctx : ProfileContext) (m : Mode) (a : Agreement) (f : Frame)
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
theorem writerless_no_view (ctx : ProfileContext) (m : Mode) (a : Agreement)
    (x : Acquired ctx m a) (w : Option Writer) (noWriter : x.writer = none) :
    validateImage ctx m a x w = none := by
  cases hv : validateImage ctx m a x w with
  | none => rfl
  | some v =>
    exfalso
    obtain ⟨_, _, hchk, hval⟩ := validate_image_checked ctx m a x w v hv
    obtain ⟨f, now, op, created, ttl, hi, _, hout, _⟩ := acquired_is_transition ctx m a x
    obtain ⟨_, himg, hrep⟩ := transition_from_admit ctx m a f now op created ttl x.copy
      (.inr (by simp [hi]))
    rw [hi] at himg
    have hok : (admitFrame ctx m a f x.copy).report.outcome = .ok v.shape := by
      rw [← hrep, hout, hchk]
    have := admit_value_writer ctx m a f x.copy x.data himg.symm v.shape hok hval
    simp [Acquired.writer] at noWriter
    simp [noWriter] at this

/-- A typed read requires the private image to be held by its current owner. -/
theorem released_image_unreadable {ctx : ProfileContext} {m : Mode} {a : Agreement}
    (v : ImageView ctx m a) (o : UPProtocol.Wires.Rpc.Owner) (dead : o ≠ .held)
    (name : List String) (i : Nat) : readImage v o name i = none := by
  simp [readImage, dead, guard]

/-- A store holding no lease at the image's own storage identity refuses every typed read. -/
theorem read_in_store_requires_lease {ctx : ProfileContext} {m : Mode} {a : Agreement}
    (store : LeaseStore) (v : ImageView ctx m a) (absent : store v.acquired.key = none)
    (name : List String) (i : Nat) : readImageIn store v name i = none := by
  simp [readImageIn, absent]

/-- `receiveCopy` reports exactly the transition's report (with its single client or replay
update), and any view it issues is projected from that same transition record's acquisition. -/
theorem receive_copy_view (ctx : ProfileContext) (m : Mode) (a : Agreement) (f : Frame)
    (now : Option Nat) (op : Unit → Bool) (created ttl : Option Nat) (copy : CopyObservation)
    (v : ImageView ctx m a) (hv : (receiveCopy ctx m a f now op created ttl copy).2 = some v) :
    (receiveCopy ctx m a f now op created ttl copy).1 =
      (assessRoute ctx m a f now op created ttl copy).1 ∧
    ∃ x : Acquired ctx m a, acquireCopy ctx m a f now op created ttl copy = some x ∧
      validateImage ctx m a x x.writer = some v := by
  refine ⟨rfl, ?_⟩
  simp only [receiveCopy, Option.bind_eq_some_iff] at hv
  exact hv

/-! ## Non-null storage and the header-only alignment boundary -/

/-- Legal access implies a non-null source allocation inside the platform address space. -/
theorem legal_access_non_null (ctx : ProfileContext) (a : Agreement) (f : Frame)
    (ok : legalAccessOK ctx a f = true) :
    f.base ≠ 0 ∧ f.base + f.capacity ≤ ctx.addressLimit := by
  unfold legalAccessOK at ok
  split at ok <;> simp at ok <;> omega

/-- An admitted frame (any accepted outcome on either path) never sits at the null
address, even with a zero-byte value. -/
theorem admitted_base_non_null (ctx : ProfileContext) (m : Mode) (a : Agreement) (f : Frame)
    (copy : CopyObservation) (s : Shape) (ok : (admitted ctx m a f copy).1.outcome = .ok s) :
    f.base ≠ 0 := by
  cases hp : precheck ctx m a f with
  | error r =>
    obtain ⟨why, hw⟩ := precheck_refuses ctx m a f r hp
    simp [admitted, admitFrame, hp, hw] at ok
  | ok x => exact (legal_access_non_null ctx a f (precheck_access ctx m a f x hp)).1

/-- On the Value branch with matching writer, judging at the null address is refused before
any field access. -/
theorem judge_value_null_refused (ctx : ProfileContext) (m : Mode) (a : Agreement)
    (x : AdmittedExtent) (c : UPProtocol.Wires.Rpc.Packet) (bs : Bytes) (w : Option Writer)
    (hSel : x.branch bs = .value) (hw : w.any (matchesWriter a) = true) :
    (judge ctx m a x c bs 0 w).outcome = .error .storage := by
  simp [judge, hSel, hw, profileReject]

/-- `req~wire-native-agreement~3`: the header-only branch performs no outer-address alignment
check and forms no inner address: it proceeds directly to the wire stage at ANY address, for
example base `65` with `A = 2`. -/
theorem header_only_no_outer_alignment (ctx : ProfileContext) (m : Mode) (a : Agreement)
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
theorem value_branch_misaligned_outer_refused (ctx : ProfileContext) (m : Mode) (a : Agreement)
    (x : AdmittedExtent) (control : UPProtocol.Wires.Rpc.Packet) (bytes : Bytes)
    (address : Nat) (writer : Option Writer) (hVal : x.branch bytes = .value)
    (hWriter : writer.any (matchesWriter a) = true)
    (hMisalign : address % a.expected.alignment ≠ 0) :
    let rep := judge ctx m a x control bytes address writer
    rep.outcome = .error .storage ∧
    rep.charge = some ⟨a.route, .storage, .nativeShape, 1, .deferred⟩ ∧
    rep.evidence.addressChecked = false := by
  simp [judge, hVal, hWriter, hMisalign, profileReject, profileCounterFor]

/-! ## Value evidence, verified rows and publication -/

/-- Admission on either path never yields a Value without complete evidence. -/
theorem admitted_value_complete (ctx : ProfileContext) (m : Mode) (a : Agreement) (f : Frame)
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
theorem judge_verified (ctx : ProfileContext) (m : Mode) (a : Agreement) (x : AdmittedExtent)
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
theorem copy_verified_is_image (ctx : ProfileContext) (m : Mode) (a : Agreement) (f : Frame)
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
    (tie : UPProtocol.Wires.Rpc.Tenure) (a : Agreement) (f : Frame) (now : Option Nat)
    (op : Unit → Bool) (created ttl : Option Nat) (copy : CopyObservation)
    (o : UPProtocol.Wires.Rpc.Outcome Shape)
    (h : (assessRoute ctx (.reply c tie) a f now op created ttl copy).1.completion = some o) :
    ∃ p shape, (assessRoute ctx (.reply c tie) a f now op created ttl copy).1.verified = some p ∧
      o = UPProtocol.Wires.Rpc.outcome p shape none := by
  cases hc : UPProtocol.Wires.Rpc.correlate c tie with
  | none => simp [assessRoute, transition, hc, profileReject] at h
  | some token =>
    simp only [assessRoute, transition, hc] at h ⊢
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
    simp [arbitrateStep, UPProtocol.Wires.Rpc.step, UPProtocol.Wires.Rpc.refuse,
      UPProtocol.Wires.Rpc.claimed, token.pending, late]

/-- A tied response from a nonmember stops at membership: the gate trace is membership only,
and the transition is the same whatever the operation outcome and clocks would have been, so
the time verdict is never consulted. -/
theorem reply_nonmember_skips_time (ctx : ProfileContext) (c : UPProtocol.Wires.Rpc.Client)
    (tie : UPProtocol.Wires.Rpc.Tenure) (a : Agreement) (f : Frame) (now : Option Nat)
    (op op' : Unit → Bool) (created ttl created' ttl' : Option Nat) (copy : CopyObservation)
    (token : UPProtocol.Wires.Rpc.Claim c)
    (ok : UPProtocol.Wires.Rpc.correlate c tie = some token)
    (missing : member c.plan f.packet.sender = false) :
    let r := assessRoute ctx (.reply c tie) a f now op created ttl copy
    r.1.gates = [.membership] ∧ r.1.outcome = .error .membership ∧ r.2 = [] ∧
      r = assessRoute ctx (.reply c tie) a f now op' created' ttl' copy := by
  simp [assessRoute, transition, ok, UPProtocol.Wires.Rpc.screen, missing,
    UPProtocol.Wires.Rpc.Screen.trace, profileReject]

/-! ## Custody and profile accounting -/

/-- Posting a charge never changes the lease store. -/
theorem post_leases (h : ProfileCustodyHistory) (frameId : Nat) (p : Plan) (route : String)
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
theorem profile_charge_at_most_once (hist : ProfileCustodyHistory) (frameId : Nat)
    (p : Plan) (route : String) (c : ProfileCharge) :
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
theorem post_counts_exact (h : ProfileCustodyHistory) (frameId : Nat) (p : Plan)
    (c : ProfileCharge) (fresh : h.charged frameId = false) (one : c.count = 1)
    (bin : c.counter = profileCounterFor c.cause) :
    (h.post frameId p c.route c).count p c.route c.counter = h.count p c.route c.counter + 1 := by
  simp [ProfileCustodyHistory.post, ProfileCustodyHistory.count, fresh, one, bin]

/-- Every other bin, plan or route is unchanged by posting. -/
theorem post_other_bins_preserved (h : ProfileCustodyHistory) (frameId : Nat) (p q : Plan)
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
theorem post_wrong_route_ignored (h : ProfileCustodyHistory) (frameId : Nat) (p : Plan)
    (route : String) (c : ProfileCharge) (wrong : c.route ≠ route) :
    h.post frameId p route c = h := by
  simp [ProfileCustodyHistory.post, wrong]

/-- Two genuine native-shape refusals of distinct frames, one bad base (`.storage`) and one bad
length (`.length`), post two debits in the `.nativeShape` bin. -/
theorem storage_and_length_post_native_shape (p : Plan) (route : String) :
    let h := (({} : ProfileCustodyHistory).post 1 p route
      ⟨route, .storage, .nativeShape, 1, .deferred⟩).post 2 p route
      ⟨route, .length, .nativeShape, 1, .deferred⟩
    h.count p route .nativeShape = 2 := by
  simp [ProfileCustodyHistory.post, ProfileCustodyHistory.count,
    ProfileCustodyHistory.charged, profileCounterFor]

/-! ## Concrete witnesses -/

/-- Demonstration native type: one aligned 64-bit scalar. -/
private def demoIdent : Identity := ⟨"Demo", 8, 8, .scalar .u64 1 8, "abi", true⟩

/-- Demonstration agreement on an unprotected route with the given path. -/
private def demoAgr (p : Path) : Agreement :=
  ⟨"demo", demoIdent, demoIdent, 0xf0e2, none, 1, ⟨some 0xf0e2, []⟩, p, none⟩

/-- Demonstration profile context with the given reader, writer and service levels. -/
private def demoCtx (r : Nat) (w : Option Nat) (s : Nat) (known : Bool := true) :
    ProfileContext :=
  { record := ⟨profileName, 0xf0e2, none⟩, domain := .rustOnly,
    ports := ⟨r, w, s, some .oneWay, false⟩, addressLimit := 2^64,
    serviceLevelKnown := known }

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
  ⟨⟨List.replicate 8 0, ⟨"pub", 1, 1, 1, 1⟩, none, 0xf0e2, true⟩, 64, 64, w, 1, 8, true⟩
private def goodWriter : Option Writer := some ⟨demoIdent, 1, none⟩
-- Valid receive: one identifier and one extent comparison, one writer comparison (on acquired
-- metadata), one private pass and check 1, one wire invocation and one Value payload copy.
#guard (assessCopy (demoCtx 2 (some 2) 2) .plain copyDemo (demoFrame goodWriter)).2 == [8]
#guard (assessCopy (demoCtx 2 (some 2) 2) .plain copyDemo (demoFrame goodWriter)).1.probes ==
  { encodingComparisons := 1, extentComparisons := 1, privateAccessChecks := 1,
    writerComparisons := 1, wireInvocations := 1, valuePayloadCopies := 1 }
#guard ((receiveCopy (demoCtx 2 (some 2) 2) .plain copyDemo (demoFrame goodWriter) none
  (fun _ => true)).2.bind fun v => readImage v .held [] 0) == some ⟨.u64, 0⟩
-- Missing writer: refused before any copy, no view, no acquisition, one writer comparison.
#guard match (assessCopy (demoCtx 2 (some 2) 2) .plain copyDemo (demoFrame none)).1.outcome with
  | .error .writer => true
  | _ => false
#guard (assessCopy (demoCtx 2 (some 2) 2) .plain copyDemo (demoFrame none)).2 == []
#guard (assessCopy (demoCtx 2 (some 2) 2) .plain copyDemo (demoFrame none)).1.probes ==
  { encodingComparisons := 1, extentComparisons := 1, writerComparisons := 1 }
#guard (receiveCopy (demoCtx 2 (some 2) 2) .plain copyDemo (demoFrame none) none
  (fun _ => true)).2.isNone
#guard (acquireCopy (demoCtx 2 (some 2) 2) .plain copyDemo (demoFrame none)).isNone
-- Wrong writer generation: the same pre-copy refusal.
#guard (assessCopy (demoCtx 2 (some 2) 2) .plain copyDemo
  (demoFrame (some ⟨demoIdent, 2, none⟩))).2 == []

end UPProtocol.Profile.Wires.Native
