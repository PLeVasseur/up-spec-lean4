import UPProtocol.Spec.Safety.ProtectedTopic
import UPProtocol.Thm.Safety.Checksum
import UPProtocol.Thm.Safety.Replay
import UPProtocol.Thm.Profile.Wires.Identity

/-!
# Fault detection and application delivery

## Main definitions
`OctetTransit` binds a corrupted frame to an earlier successful encoding.

## Main theorems
`fault_refused` excludes delivery under this fault, independently of sender-slot state.

## up-spec References
* up-l1/wires/e2e/frame-checks-and-refusals.adoc `req~wire-e2e-decode-failure-advances~1`
* up-l1/wires/e2e-profile-v1/data-id-derivation.adoc `req~wire-e2e-data-id-profile-v1~2`
* safety/requirements/up-rust/up-l1/wires/e2e/data-id-derivation.adoc
  `req~ssr-e2e-authority-context-checked~1`, `req~ssr-e2e-locality-agreement-checked~1`
* safety/requirements/up-rust/up-l1/wires/e2e/receiving-declarations.adoc
  `req~ssr-e2e-receiving-contexts-compared~1`
* safety/requirements/up-rust/up-l1/wires/e2e/sender-membership-checks.adoc
  `req~ssr-e2e-membership-check-order~1`
* safety/requirements/up-rust/up-l1/wires/e2e/sending-state-and-counters.adoc
  `req~ssr-e2e-counter-limit-refused~1`, `req~ssr-e2e-counter-per-encode~1`
-/

namespace UPProtocol.Safety

private theorem configureRoute_eq_some_iff (p : Wires.E2E.Plan) (ids : List Nat) :
    Wires.E2E.configureRoute p = some ids ↔ Wires.E2E.validate p = .ok ids := by
  unfold Wires.E2E.configureRoute Wires.E2E.enable
  split <;> simp_all [Except.toOption]

/-- `channelReady` holds iff `checkChannel` succeeds with a validated receiving
plan carrying all lower-layer invariants. -/
theorem channel_ready_iff_ok (c : Channel) :
    channelReady c = true ↔
      originatable c.formats = true ∧
      Basics.endpoint (some c.source) Basics.UUri.topic = true ∧
      Wires.E2E.configureRoute (channelPlan c) = some [c.dataId.toNat] ∧
      1 ≤ c.limit ∧ c.limit ≤ 255 ∧ 32 + c.maxInner < 2^32 ∧ c.additionalSenders = [] := by
  rw [configureRoute_eq_some_iff]
  unfold channelReady checkChannel
  by_cases hFmt : originatable c.formats = true
  · simp only [hFmt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hEnd : Basics.endpoint (some c.source) Basics.UUri.topic = true
    · simp only [hEnd, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      unfold Profile.Wires.Identity.validateReceiving
      dsimp only [channelReceivingPlan]
      split
      next iss hVal =>
        split at hVal
        · cases hVal
        · next err hErr =>
            simp [hErr, Except.isOk, Except.toBool]
      next vp hVal =>
        split at hVal
        · next ids hOk =>
            cases hVal
            by_cases single : c.additionalSenders = []
            case neg => simp [single, Except.isOk, Except.toBool]
            simp only [single, ne_eq, not_true_eq_false, ↓reduceIte, and_true]
            by_cases hId : ids = [c.dataId.toNat]
            · subst hId
              simp only [not_true_eq_false, ↓reduceIte, hOk, true_and]
              by_cases hLim : 1 ≤ c.limit ∧ c.limit ≤ 255
              · simp only [hLim, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                  true_and]
                by_cases hExt : 32 + c.maxInner < 2^32
                · simp [hExt, Except.isOk, Except.toBool]
                · simp [hExt, Except.isOk, Except.toBool]
              · simp [hLim, Except.isOk, Except.toBool]; omega
            · simp [hId, hOk, Except.isOk, Except.toBool]
        · cases hVal
    · simp [hEnd, Except.isOk, Except.toBool]
  · simp [hFmt, Except.isOk, Except.toBool]

/-- Largest admitted inner payload plus framing always fits the unsigned extent. -/
theorem extent_fits (c : Channel) (ok : channelReady c = true) :
    32 + c.maxInner < 2^32 :=
  ((channel_ready_iff_ok c).mp ok).2.2.2.2.2.1

/-- An installed protected format is originatable and unambiguous in the agreement. -/
theorem distinct_format (c : Channel) (ok : channelReady c = true) :
    c.formats.agreed ∧ c.formats.outer.val ≠ 0 ∧ c.formats.outer ≠ c.formats.inner ∧
    c.formats.outer ≠ c.formats.native ∧ c.formats.outer ∉ c.formats.others := by
  have hOrig := ((channel_ready_iff_ok c).mp ok).1
  simp [originatable] at hOrig
  grind

/-- Setup rederives the declared ID from both locality declarations and the bound tuple. -/
theorem setup_identity (c : Channel) (ok : channelReady c = true) :
    Wires.E2E.configureRoute (channelPlan c) = some [c.dataId.toNat] :=
  ((channel_ready_iff_ok c).mp ok).2.2.1

/-- Missing sender locality or conflicting contexts return a typed
`ChannelError.receivingPlanRefused` carrying receiving role, sending role, sender and
problem cause instead of erasing to `false`/`none`. -/
theorem check_channel_preserves_receiving_issue (c : Channel)
    (hFmt : originatable c.formats = true)
    (hEnd : Basics.endpoint (some c.source) Basics.UUri.topic = true)
    (iss : Profile.Wires.Identity.ReceivingIssue)
    (hBad : Profile.Wires.Identity.validateReceiving (channelReceivingPlan c) = .error iss) :
    checkChannel c = .error (.receivingPlanRefused iss) ∧
    iss.receivingRole = "protected-topic-receiver" := by
  refine ⟨by simp [checkChannel, hFmt, hEnd, hBad], ?_⟩
  unfold Profile.Wires.Identity.validateReceiving at hBad
  split at hBad
  · contradiction
  · cases hBad; rfl

/-- The validation result preserves the shared cause and exactly the affected sources
under any permutation of the declarations, even before the single-publisher gate. -/
theorem shared_channel_coverage (c : Channel) (rs : List Wires.E2E.Relation)
    (perm : (channelPlan c).senders.Perm rs) (bad : (Wires.E2E.context c.locality).isNone)
    (fmt : originatable c.formats) (endpoint : Basics.endpoint (some c.source) Basics.UUri.topic)
    (iss : Profile.Wires.Identity.ReceivingIssue)
    (failed : Profile.Wires.Identity.validateReceiving (channelReceivingPlan c) = .error iss) :
    checkChannel c = .error (.receivingPlanRefused iss) ∧
    iss.receivingRole = "protected-topic-receiver" ∧ iss.origin = .receiver ∧
    iss.sendingRole = none ∧
    ∀ u, u ∈ iss.affectedSenders ↔ ∃ r ∈ rs, r.sender = u := by
  have pass := check_channel_preserves_receiving_issue c fmt endpoint iss failed
  have all := Profile.Wires.Identity.locality_coverage (channelReceivingPlan c) iss rs
    perm bad failed
  have first := all (rawSource c.source)
  exact ⟨pass.1, pass.2, first.1, first.2.1, fun u => (all u).2.2⟩

/-- The runtime slot never handles another relation alongside its publisher. -/
theorem ready_single_publisher (c : Channel) (ok : channelReady c) :
    (channelPlan c).senders = [publisherRelation c] := by
  simp [channelPlan, ((channel_ready_iff_ok c).mp ok).2.2.2.2.2.2]

/-- Starting a publisher samples one incarnation and initializes its sole sequence at zero. -/
theorem starts_at_zero (c : Channel) (n : Nat) (s : Sender) (ok : openPublisher c n = some s) :
    s.channel = c ∧ s.epoch.val = n ∧ s.next = 0 := by
  unfold openPublisher at ok
  split at ok
  · split at ok <;> cases ok
    exact ⟨rfl, rfl, rfl⟩
  · contradiction

/-- The sole linearization point consumes even when encoding fails after reservation. -/
theorem send_transition (s : Sender) (x : SendAttempt) :
    let after := (encode s x.bytes x.busy x.fail).sender
    after.channel = s.channel ∧ after.epoch = s.epoch ∧
    after.next = if x.busy ∨ 2^48 ≤ s.next then s.next else s.next + 1 := by
  dsimp only [encode]
  split
  · simp_all
  split
  · simp_all
  split <;> simp_all

/-- Arbitrary serialized attempts preserve role, ID and incarnation and cannot wrap. -/
theorem sender_continuity (s : Sender) (xs : List SendAttempt) (bound : s.next ≤ 2^48) :
    let after := sendTrace s xs
    after.channel = s.channel ∧ after.epoch = s.epoch ∧
      s.next ≤ after.next ∧ after.next ≤ 2^48 := by
  induction xs generalizing s with
  | nil => exact ⟨rfl, rfl, Nat.le_refl _, bound⟩
  | cons x xs ih =>
    let next := (encode s x.bytes x.busy x.fail).sender
    obtain ⟨chan, epoch, step⟩ := send_transition s x
    have bounds : s.next ≤ next.next ∧ next.next ≤ 2^48 := by
      unfold next
      rw [step]
      split <;> omega
    obtain ⟨fixed, same, mono, limit⟩ := ih next bounds.2
    exact ⟨fixed.trans chan, same.trans epoch, Nat.le_trans bounds.1 mono, limit⟩

/-- Exhaustion is absorbing, including after retries or overlapping calls. -/
theorem exhausted_trace (s : Sender) (xs : List SendAttempt) (limit : s.next = 2^48) :
    sendTrace s xs = s := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change sendTrace (encode s x.bytes x.busy x.fail).sender xs = s
    simpa [encode, limit, apply_ite Emission.sender] using ih

/-- SS11 at the last counter, including a post-consumption failure. -/
theorem final_counter (s : Sender) (last : s.next = 2^48 - 1) (bs : List UInt8) (fail : Bool) :
    let after := (encode s bs false fail).sender
    after.next = 2^48 ∧ (encode after bs false false).error = some .exhausted ∧
      (encode after bs false false).block = none := by
  have h := (send_transition s ⟨bs, false, fail⟩).2.2
  have eq : (encode s bs false fail).sender.next = 2^48 := by simpa [last] using h
  refine ⟨eq, ?_⟩
  generalize hx : (encode s bs false fail).sender = q at *
  simp [encode, eq]

/-- Every emitted block is sealed over the earlier application encoding. -/
theorem emitted_sealed (s : Sender) (bs : List UInt8) (b : Block)
    (sent : (encode s bs false false).block = some b) :
    b.payload = bs ∧ b.tag = crc (covered b) := by
  simp only [encode, Bool.false_eq_true, ite_false] at sent
  split at sent
  · contradiction
  split at sent
  · contradiction
  cases sent
  exact ⟨rfl, rfl⟩

/-- Even a perfect frame cannot bypass the pre-substitution empty-authority gate. -/
theorem undeclared_precedes_ttl (c : Channel) (e : Envelope) (h : History) (u : Basics.UUri)
    (source : e.attributes.source = some u) (empty : u.authorityName.isEmpty = true)
    (other : rawSource u ≠ rawSource c.source) (metadata : metadataOK e = true)
    (bound : e.outer.size ≤ 32 + c.maxInner)
    (metaBound : e.metadataWorkBytes ≤ c.maxMetadataBytes) :
    (receive c h e none false).error = some .undeclaredSource ∧
    (receive c h e none false).history.ref = h.ref := by
  have name : (rawSource u).authority.isEmpty = true := empty
  simp [receive, receiveCore, preflight, Nat.not_lt.mpr bound, Nat.not_lt.mpr metaBound, metadata,
    source, Wires.E2E.member, Wires.E2E.required, name, channelPlan, publisherRelation, other]

/-- Raw metadata exceeding `c.maxMetadataBytes` is refused immediately as
`.oversized` before string traversal or membership checks. -/
theorem metadata_oversized_refused_first (c : Channel) (e : Envelope)
    (hOver : c.maxMetadataBytes < e.metadataWorkBytes) :
    preflight c e = some .oversized := by
  simp [preflight, hOver]

/-- The abstract metadata charge covers the actual encoded byte extent of every
inspected text field, including malformed multi-byte input. -/
theorem text_bytes_charged (e : Envelope) :
    (e.attributes.traceparent.map String.utf8ByteSize).getD 0 ≤ e.metadataWorkBytes ∧
    (e.attributes.token.map String.utf8ByteSize).getD 0 ≤ e.metadataWorkBytes ∧
    (e.attributes.source.map fun u => u.authorityName.utf8ByteSize).getD 0 ≤
      e.metadataWorkBytes ∧
    (e.attributes.sink.map fun u => u.authorityName.utf8ByteSize).getD 0 ≤
      e.metadataWorkBytes := by
  simp only [Envelope.metadataWorkBytes]
  omega

/-- Passing preflight bounds the traceparent by the configured byte limit. -/
theorem admitted_text_within_bytes (c : Channel) (e : Envelope) (t : String)
    (admitted : preflight c e = none) (trace : e.attributes.traceparent = some t) :
    t.utf8ByteSize ≤ c.maxMetadataBytes := by
  have charged := (text_bytes_charged e).1
  simp only [trace, Option.map_some, Option.getD_some] at charged
  have fits : e.metadataWorkBytes ≤ c.maxMetadataBytes := by
    apply Nat.le_of_not_lt
    intro over
    simp [preflight, over] at admitted
  exact Nat.le_trans charged fits

/-- Missing protection is refused before any framing, contention or replay effect. -/
theorem unprotected_before_wire (c : Channel) (e : Envelope) (h : History) (wall : Option Nat)
    (busy : Bool) (admitted : preflight c e = none) (fresh : expiry e wall = none)
    (missing : e.payload = none ∨ e.attributes.encoding ≠ some c.formats.outer) :
    receive c h e wall busy = ⟨h, some .unprotected, none, none⟩ := by
  rcases missing with absent | wrong
  · simp [receive, receiveCore, admitted, takeSampleCore, fresh, protection, absent]
  · simp [receive, receiveCore, admitted, takeSampleCore, fresh, protection, wrong]

/-- Wire acceptance is irreversible even if no application value can be produced. -/
theorem decode_failure_commits (c : Channel) (h : History) (b : Block)
    (ok : (replay c.increasing c.limit h.ref (stampOf b)).refusal = none)
    (bad : decode b.payload = none) :
    (deliver c h b).error = some .inner ∧
    (deliver c h b).history.ref = (replay c.increasing c.limit h.ref (stampOf b)).next := by
  simp [deliver, refuse, remember, ok, bad]

/-- Corrupt frames cannot acquire a slot or alter sender history. -/
theorem corrupt_before_lock (c : Channel) (h : History) (e : Envelope) (b : Block)
    (wall : Option Nat) (busy : Bool) (parsed : parseBlock e.outer = some b)
    (bad : crc (covered b) ≠ b.tag) :
    (receive c h e wall busy).value = none ∧ (receive c h e wall busy).history.ref = h.ref := by
  unfold receive receiveCore takeSampleCore decodeSample
  cases preflight c e <;> cases expiry e wall <;> cases protection c e <;>
    cases expectedId c e <;> simp [parsed, checkBlock, bad]

/-- One substituted covered octet is detected for any prior emission and any receiver. -/
theorem fault_refused (c : Channel) (h : History) (x : Transit) (wall : Option Nat)
    (busy : Bool) (fault : OctetTransit c x) :
    (receive c h x.received wall busy).value = none := by
  obtain ⟨_, _, sent, observed, emitted, parsed, kept, change⟩ := fault
  have tag := (emitted_sealed _ _ _ emitted).2
  have bad : crc (covered observed) ≠ observed.tag := by
    rw [kept, tag]
    exact Ne.symm (single_octet_detected _ _ change)
  exact (corrupt_before_lock c h x.received observed wall busy parsed bad).1

/-- Any successful push `takeSample` ran TTL, protection, framing, and E2E decode
without re-running `preflight`. -/
theorem takeSample_accepted_checks (c : Channel) (h : History) (e : Envelope) (wall : Option Nat)
    (busy : Bool) (v : UInt8) (ok : (takeSample c h e wall busy).value = some v) :
    expiry e wall = none ∧ protection c e = none ∧ busy = false ∧
      ∃ id b, expectedId c e = some id ∧ parseBlock e.outer = some b ∧
        checkBlock c.dataId id e.outer.size b = none ∧ decode b.payload = some v := by
  unfold takeSample takeSampleCore decodeSample at ok
  dsimp only at ok
  repeat split at ok <;> try contradiction
  unfold deliver at ok
  dsimp only at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  · grind

/-- Exact stage multiplicity of the single-execution `takeSampleCore` transition: TTL runs once,
protection runs once iff TTL passes, decode runs once iff both TTL and protection pass, and
preflight never runs. -/
theorem takeSampleCore_counts_exact (c : Channel) (h : History) (e : Envelope) (wall : Option Nat)
    (busy : Bool) :
    (takeSampleCore c h e wall busy).1 = takeSample c h e wall busy ∧
    (∀ why, expiry e wall = some why →
      (takeSampleCore c h e wall busy).2 = ⟨0, 1, 0, 0⟩) ∧
    (expiry e wall = none → ∀ why, protection c e = some why →
      (takeSampleCore c h e wall busy).2 = ⟨0, 1, 1, 0⟩) ∧
    (expiry e wall = none → protection c e = none →
      (takeSampleCore c h e wall busy).2 = ⟨0, 1, 1, 1⟩) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro why hexp; simp [takeSampleCore, hexp]
  · intro hexp why hprot; simp [takeSampleCore, hexp, hprot]
  · intro hexp hprot; simp [takeSampleCore, hexp, hprot]

/-- Any successful immediate receive went through outer admission and checksum judgment. -/
theorem accepted_checks (c : Channel) (h : History) (e : Envelope) (wall : Option Nat)
    (busy : Bool) (v : UInt8) (ok : (receive c h e wall busy).value = some v) :
    preflight c e = none ∧ expiry e wall = none ∧ protection c e = none ∧ busy = false ∧
      ∃ id b, expectedId c e = some id ∧ parseBlock e.outer = some b ∧
        checkBlock c.dataId id e.outer.size b = none ∧ decode b.payload = some v := by
  unfold receive receiveCore takeSampleCore decodeSample at ok
  dsimp only at ok
  repeat split at ok <;> try contradiction
  unfold deliver at ok
  dsimp only at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  · grind

/-- Successful verification forces equality to the per-frame numerical expectation. -/
theorem verified_identity (declared expected : UInt32) (size : Nat) (b : Block)
    (ok : checkBlock declared expected size b = none) :
    number (b.header.take 4) = declared.toNat ∧ declared = expected := by
  unfold checkBlock at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  split at ok <;> grind

/-- Widths hold even before semantic admission. Invalid UUID versions still fail metadata. -/
theorem envelope_widths (e : Envelope) :
    e.attributes.ttl.val < 2^32 ∧ e.idTimeMs < 2^48 := by
  refine ⟨e.attributes.ttl.isLt, ?_⟩
  unfold Envelope.idTimeMs
  cases e.attributes.id with
  | none => decide
  | some id =>
    change id.msb.val / 65536 < 2^48
    have bound := id.msb.isLt
    omega

/-- A losing try-lock after a verified block records only that block's possible loss,
preserving the running reference, last publication and cumulative count. -/
theorem busy_records_stamp (c : Channel) (h : History) (e : Envelope) (b : Block)
    (id : UInt32) (derived : expectedId c e = some id) (parsed : parseBlock e.outer = some b)
    (valid : checkBlock c.dataId id e.outer.size b = none) :
    let r := decodeSample c h e true
    r.error = some .busy ∧ r.history.ref = h.ref ∧
    r.history.evidence = Wires.Replay.missed h.evidence (stampOf b).toWires ∧
    r.history.adoption = h.adoption ∧ r.history.neverArrived = h.neverArrived := by
  simp [decodeSample, derived, parsed, valid, contend, refuse]

/-- Both contention and all verdicts, including decode failure after commitment, preserve
the two fixed lists and distinct observation invariant. -/
theorem decode_bounded (c : Channel) (h : History) (e : Envelope) (busy : Bool)
    (ok : h.bounded) : (decodeSample c h e busy).history.bounded := by
  unfold decodeSample
  split
  · exact ok
  split
  · exact ok
  split
  · exact ok
  split
  · exact (contend_bounded _ _ ok).1
  unfold deliver
  dsimp only
  split
  · exact remember_bounded _ _ _ ok
  split <;> exact remember_bounded _ _ _ ok

/-- Push take preserves the evidence bounds even when it exits before decode. -/
theorem take_bounded (c : Channel) (h : History) (e : Envelope) (wall : Option Nat) (busy : Bool)
    (sc : StageCounts) (ok : h.bounded) :
    (takeSampleCore c h e wall busy sc).1.history.bounded := by
  unfold takeSampleCore
  split
  · exact ok
  split
  · exact ok
  exact decode_bounded _ _ _ _ ok

/-- Raw pull cannot add evidence before admission. -/
theorem receive_bounded (c : Channel) (h : History) (e : Envelope) (wall : Option Nat)
    (busy : Bool) (ok : h.bounded) : (receive c h e wall busy).history.bounded := by
  unfold receive receiveCore
  split
  · exact ok
  exact take_bounded _ _ _ _ _ _ ok

/-- SS11. Failed encoding at five consumes exactly one value. A retry carries six. -/
theorem failed_five (s : Sender) (five : s.next = 5) :
    let failed := encode s [] false true
    let retried := encode failed.sender [] false false
    failed.block = none ∧ failed.error = some .encode ∧
      retried.block = some (sealBlock (header s.channel ⟨s.epoch.val, 6⟩ 0) []) ∧
      retried.sender.next = 7 := by
  simp [encode, five]

private theorem checkChannel_of_validate_error (c : Channel)
    (hFmt : originatable c.formats = true)
    (hEnd : Basics.endpoint (some c.source) Basics.UUri.topic = true)
    (iss : Wires.E2E.Issue) (orig : Profile.Wires.Identity.IssueOrigin)
    (hVal : Wires.E2E.validate (channelPlan c) = .error iss)
    (hOrig : Profile.Wires.Identity.issueOrigin (channelPlan c) = orig) :
    checkChannel c = .error (.receivingPlanRefused
      ⟨iss.route, "protected-topic-receiver", orig.sendingRole,
        iss.sender, iss.problem, orig, iss.affectedSenders⟩) ∧
    channelReady c = false := by
  have hVR : Profile.Wires.Identity.validateReceiving (channelReceivingPlan c) =
      .error ⟨iss.route, "protected-topic-receiver", orig.sendingRole,
        iss.sender, iss.problem, orig, iss.affectedSenders⟩ := by
    unfold Profile.Wires.Identity.validateReceiving
    dsimp only [channelReceivingPlan]
    split
    · next hEq => rw [hVal] at hEq; cases hEq
    · next err hEq => rw [hVal] at hEq; cases hEq; rw [hOrig]
  have hChk : checkChannel c = .error (.receivingPlanRefused
      ⟨iss.route, "protected-topic-receiver", orig.sendingRole,
        iss.sender, iss.problem, orig, iss.affectedSenders⟩) := by
    simp [checkChannel, hFmt, hEnd, hVR]
  exact ⟨hChk, by simp [channelReady, hChk, Except.isOk, Except.toBool]⟩

/-- (`req~ssr-e2e-authority-context-checked~1`): when an empty-authority source uses a
declared locality that disagrees with the receiver's independently configured authority,
`checkChannel` refuses with `.authorityMismatch` naming the receiving role (and `channelReady`
is `false`), even when `locality = peer`. -/
theorem receiver_authority_mismatch_refused (c : Channel) (here peerCtx : String)
    (hFmt : originatable c.formats = true)
    (hEnd : Basics.endpoint (some c.source) Basics.UUri.topic = true)
    (hEmpty : c.source.authorityName.isEmpty = true)
    (hLocNe : c.locality ≠ .missing) (hPeerNe : c.peer ≠ .missing)
    (hLoc : Wires.E2E.context c.locality = some here)
    (hPeer : Wires.E2E.context c.peer = some peerCtx)
    (hRes : 0x8000 ≤ c.resource ∧ c.resource < 0xffff)
    (single : c.additionalSenders = [])
    (hMis : Wires.E2E.authorityAgreement c.receiverConfigured c.locality = .ok false) :
    checkChannel c = .error (.receivingPlanRefused
      ⟨routeKey c, "protected-topic-receiver", none, some (rawSource c.source),
        .authorityMismatch, .receiver, [rawSource c.source]⟩) ∧
    channelReady c = false := by
  have hVal : Wires.E2E.validate (channelPlan c) =
      .error ⟨routeKey c, "receiver", some (rawSource c.source), .authorityMismatch,
        [rawSource c.source]⟩ := by
    simp [Wires.E2E.validate, channelPlan, routeKey, hLocNe, hLoc, Wires.E2E.validRouteKey,
      hRes.1, hRes.2, Wires.E2E.collectIDs, Wires.E2E.checkRelation, publisherRelation,
      hPeerNe, hPeer, Wires.E2E.required, rawSource, hEmpty, hMis,
      Wires.E2E.emptyAuthoritySenders, single]
    rfl
  have hOrig : Profile.Wires.Identity.issueOrigin (channelPlan c) = .receiver := by
    simp [Profile.Wires.Identity.issueOrigin, Profile.Wires.Identity.validateTagged,
      Profile.Wires.Identity.collectIDsTagged, Profile.Wires.Identity.checkRelationTagged,
      channelPlan, routeKey, hLocNe, hLoc, Wires.E2E.validRouteKey, hRes.1, hRes.2,
      publisherRelation, hPeerNe, hPeer, Wires.E2E.required, rawSource, hEmpty, hMis,
      Wires.E2E.emptyAuthoritySenders, single]
    rfl
  simpa [Profile.Wires.Identity.IssueOrigin.sendingRole] using
    checkChannel_of_validate_error c hFmt hEnd _ .receiver hVal hOrig

/-- (`req~ssr-e2e-authority-context-checked~1`): when the receiver's independently
configured authority matches `locality` but the publisher's independently configured authority
disagrees with `peer` on an empty-authority source, `checkChannel` refuses with
`.authorityMismatch` naming `"publisher"`. -/
theorem peer_authority_mismatch_refused (c : Channel) (here peerCtx : String)
    (hFmt : originatable c.formats = true)
    (hEnd : Basics.endpoint (some c.source) Basics.UUri.topic = true)
    (hEmpty : c.source.authorityName.isEmpty = true)
    (hLocNe : c.locality ≠ .missing) (hPeerNe : c.peer ≠ .missing)
    (hLoc : Wires.E2E.context c.locality = some here)
    (hPeer : Wires.E2E.context c.peer = some peerCtx)
    (hRes : 0x8000 ≤ c.resource ∧ c.resource < 0xffff)
    (hRecOk : Wires.E2E.authorityAgreement c.receiverConfigured c.locality = .ok true)
    (hPeerMis : Wires.E2E.authorityAgreement c.peerConfigured c.peer = .ok false) :
    checkChannel c = .error (.receivingPlanRefused
      ⟨routeKey c, "protected-topic-receiver", some "publisher", some (rawSource c.source),
        .authorityMismatch, .senderRelation "publisher", [rawSource c.source]⟩) ∧
    channelReady c = false := by
  have hVal : Wires.E2E.validate (channelPlan c) =
      .error ⟨routeKey c, "publisher", some (rawSource c.source), .authorityMismatch,
        [rawSource c.source]⟩ := by
    simp [Wires.E2E.validate, channelPlan, routeKey, hLocNe, hLoc, Wires.E2E.validRouteKey,
      hRes.1, hRes.2, Wires.E2E.collectIDs, Wires.E2E.checkRelation, publisherRelation,
      hPeerNe, hPeer, Wires.E2E.required, rawSource, hEmpty, hRecOk, hPeerMis]
    rfl
  have hOrig : Profile.Wires.Identity.issueOrigin (channelPlan c) =
      .senderRelation "publisher" := by
    simp [Profile.Wires.Identity.issueOrigin, Profile.Wires.Identity.validateTagged,
      Profile.Wires.Identity.collectIDsTagged, Profile.Wires.Identity.checkRelationTagged,
      channelPlan, routeKey, hLocNe, hLoc, Wires.E2E.validRouteKey, hRes.1, hRes.2,
      publisherRelation, hPeerNe, hPeer, Wires.E2E.required, rawSource, hEmpty, hRecOk, hPeerMis]
    rfl
  simpa [Profile.Wires.Identity.IssueOrigin.sendingRole] using
    checkChannel_of_validate_error c hFmt hEnd _ (.senderRelation "publisher") hVal hOrig

/-- (`req~ssr-e2e-locality-agreement-checked~1`, `req~ssr-e2e-receiving-contexts-compared~1`):
sender-versus-receiver locality disagreement is kept strictly separate from
configuration-versus-declaration checks; when both configured authorities match their own
declarations but `peer ≠ locality` on an empty-authority source, `checkChannel` refuses with
`.localityConflict`. -/
theorem locality_conflict_separate_from_config (c : Channel) (here peerCtx : String)
    (hFmt : originatable c.formats = true)
    (hEnd : Basics.endpoint (some c.source) Basics.UUri.topic = true)
    (hEmpty : c.source.authorityName.isEmpty = true)
    (hLocNe : c.locality ≠ .missing) (hPeerNe : c.peer ≠ .missing)
    (hLoc : Wires.E2E.context c.locality = some here)
    (hPeer : Wires.E2E.context c.peer = some peerCtx)
    (hDiff : peerCtx ≠ here)
    (hRes : 0x8000 ≤ c.resource ∧ c.resource < 0xffff)
    (hRecOk : Wires.E2E.authorityAgreement c.receiverConfigured c.locality = .ok true)
    (hPeerOk : Wires.E2E.authorityAgreement c.peerConfigured c.peer = .ok true) :
    checkChannel c = .error (.receivingPlanRefused
      ⟨routeKey c, "protected-topic-receiver", some "publisher", some (rawSource c.source),
        .localityConflict, .senderRelation "publisher", [rawSource c.source]⟩) ∧
    channelReady c = false := by
  have hVal : Wires.E2E.validate (channelPlan c) =
      .error ⟨routeKey c, "publisher", some (rawSource c.source), .localityConflict,
        [rawSource c.source]⟩ := by
    simp [Wires.E2E.validate, channelPlan, routeKey, hLocNe, hLoc, Wires.E2E.validRouteKey,
      hRes.1, hRes.2, Wires.E2E.collectIDs, Wires.E2E.checkRelation, publisherRelation,
      hPeerNe, hPeer, hDiff, Wires.E2E.required, rawSource, hEmpty, hRecOk, hPeerOk]
    rfl
  have hOrig : Profile.Wires.Identity.issueOrigin (channelPlan c) =
      .senderRelation "publisher" := by
    simp [Profile.Wires.Identity.issueOrigin, Profile.Wires.Identity.validateTagged,
      Profile.Wires.Identity.collectIDsTagged, Profile.Wires.Identity.checkRelationTagged,
      channelPlan, routeKey, hLocNe, hLoc, Wires.E2E.validRouteKey, hRes.1, hRes.2,
      publisherRelation, hPeerNe, hPeer, hDiff, Wires.E2E.required, rawSource, hEmpty,
      hRecOk, hPeerOk]
    rfl
  simpa [Profile.Wires.Identity.IssueOrigin.sendingRole] using
    checkChannel_of_validate_error c hFmt hEnd _ (.senderRelation "publisher") hVal hOrig

-- Concrete guards separating configured deployment authorities from declared
-- localities on an empty-source named-locality channel:
private def lrc85Base : Channel :=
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
    receiverConfigured := .unconfigured,
    peerConfigured := .unconfigured }

-- Unconfigured receiver on empty-source named-locality channel is refused as authorityMismatch.
#guard match checkChannel lrc85Base with
  | .error (.receivingPlanRefused iss) =>
      iss.receivingRole == "protected-topic-receiver" && iss.sendingRole.isNone &&
        iss.problem == .authorityMismatch
  | _ => false

-- Matching receiver authority + unconfigured publisher is refused as publisher authorityMismatch.
#guard match checkChannel { lrc85Base with receiverConfigured := .name "publisher.example" } with
  | .error (.receivingPlanRefused iss) =>
      iss.receivingRole == "protected-topic-receiver" &&
        iss.sendingRole == some "publisher" && iss.problem == .authorityMismatch
  | _ => false

-- Both configured authorities matching their own declarations, differing localities -> conflict.
#guard match checkChannel { lrc85Base with
    locality := .named "a.example", receiverConfigured := .name "a.example",
    peer := .explicitNone, peerConfigured := .unconfigured } with
  | .error (.receivingPlanRefused iss) =>
      iss.receivingRole == "protected-topic-receiver" &&
        iss.sendingRole == some "publisher" && iss.problem == .localityConflict
  | _ => false

-- Matching both configured authorities to their agreeing named localities succeeds.
#guard channelReady { lrc85Base with
  receiverConfigured := .name "publisher.example",
  peerConfigured := .name "publisher.example" }

-- Explicit non-empty source with differing contexts passes without requiring locality equality.
#guard channelReady { lrc85Base with
  source := { lrc85Base.source with authorityName := "publisher.example" },
  locality := .explicitNone, receiverConfigured := .unconfigured,
  peer := .named "other.example", peerConfigured := .name "other.example" }

/-! ### `carriedId` universal boundary and round-trip theorems -/

/-- Any `n < 65536` (including `0` and `65535`) narrows to `some ⟨n, h⟩`. -/
theorem carriedId_of_lt (n : Nat) (h : n < 65536) :
    carriedId n = some ⟨n, h⟩ := by
  simp [carriedId, h]

/-- Any `n ≥ 65536` (including exact boundary `65536`) is rejected with `none`. -/
theorem carriedId_of_ge (n : Nat) (h : 65536 ≤ n) :
    carriedId n = none := by
  have hNotLt : ¬ (n < 65536) := by omega
  simp [carriedId, hNotLt]

/-- Exact 16-bit boundary pair: `65535` succeeds and `65536` is rejected. -/
theorem carriedId_boundary_pair :
    carriedId 65535 = some ⟨65535, by omega⟩ ∧ carriedId 65536 = none :=
  ⟨rfl, rfl⟩

/-- Complete iff characterization of `carriedId`. -/
theorem carriedId_eq_some_iff (n : Nat) (id : Basics.Id16) :
    carriedId n = some id ↔ id.val = n := by
  constructor
  · intro h
    unfold carriedId at h
    split at h
    · cases h; rfl
    · cases h
  · intro h
    subst h
    simp [carriedId, id.isLt]

/-- Every `Basics.Id16` round-trips through `carriedId`. -/
theorem carriedId_round_trip (id : Basics.Id16) :
    carriedId id.val = some id := by
  simp [carriedId, id.isLt]

/-! ### `checkBlock` complete 3-error-constructor pinning and iff theorems -/

/-- A header extent disagreeing with `size` is refused first with `some .corrupt`, regardless of
CRC or ID agreement. -/
theorem checkBlock_size_mismatch (declared expected : UInt32) (size : Nat) (b : Block)
    (hSize : number ((b.header.drop 4).take 4) ≠ size) :
    checkBlock declared expected size b = some .corrupt := by
  simp [checkBlock, hSize]

/-- A failing checksum (`crc (covered b) ≠ b.tag`) is refused first with `some .corrupt`,
regardless of header ID or `declared`/`expected` agreement. -/
theorem checkBlock_crc_mismatch (declared expected : UInt32) (size : Nat) (b : Block)
    (hCrc : crc (covered b) ≠ b.tag) :
    checkBlock declared expected size b = some .corrupt := by
  simp [checkBlock, hCrc]

/-- After size and CRC pass, a header Data-ID disagreeing with `declared` is refused with exact
`some .undeclaredId` before comparing `declared` against `expected`. -/
theorem checkBlock_undeclared_id (declared expected : UInt32) (size : Nat) (b : Block)
    (hSize : number ((b.header.drop 4).take 4) = size) (hCrc : crc (covered b) = b.tag)
    (hId : number (b.header.take 4) ≠ declared.toNat) :
    checkBlock declared expected size b = some .undeclaredId := by
  simp [checkBlock, hSize, hCrc, hId]

/-- After size, CRC and header Data-ID match `declared`, a disagreement `declared ≠ expected` is
refused with exact `some .mismatch`. -/
theorem checkBlock_mismatch (declared expected : UInt32) (size : Nat) (b : Block)
    (hSize : number ((b.header.drop 4).take 4) = size) (hCrc : crc (covered b) = b.tag)
    (hId : number (b.header.take 4) = declared.toNat) (hMis : declared ≠ expected) :
    checkBlock declared expected size b = some .mismatch := by
  simp [checkBlock, hSize, hCrc, hId, hMis]

/-- Complete acceptance iff for `checkBlock`: returns `none` iff extent, CRC, header ID and
`declared = expected` all match. -/
theorem checkBlock_ok_iff (declared expected : UInt32) (size : Nat) (b : Block) :
    checkBlock declared expected size b = none ↔
      number ((b.header.drop 4).take 4) = size ∧
      crc (covered b) = b.tag ∧
      number (b.header.take 4) = declared.toNat ∧
      declared = expected := by
  unfold checkBlock
  split
  · rename_i h1
    constructor
    · intro h; cases h
    · rintro ⟨hs, hc, _, _⟩
      rcases h1 with h | h
      · exact absurd hs h
      · exact absurd hc h
  · rename_i h1
    split
    · rename_i h2
      constructor
      · intro h; cases h
      · rintro ⟨_, _, hi, _⟩; exact absurd hi h2
    · rename_i h2
      split
      · rename_i h3
        constructor
        · intro h; cases h
        · rintro ⟨_, _, _, he⟩; exact absurd he h3
      · rename_i h3
        have hSize : number ((b.header.drop 4).take 4) = size :=
          Classical.byContradiction fun hn => h1 (Or.inl hn)
        have hCrc : crc (covered b) = b.tag :=
          Classical.byContradiction fun hn => h1 (Or.inr hn)
        have hId : number (b.header.take 4) = declared.toNat :=
          Classical.byContradiction h2
        have hEq : declared = expected := Classical.byContradiction h3
        simp [hSize, hCrc, hId, hEq]

/-- Inner application decode failure after wire acceptance commits the replay state AND credits
the `.inner` refusal counter. -/
theorem deliver_inner_refused_increments (c : Channel) (h : History) (b : Block)
    (ok : (replay c.increasing c.limit h.ref (stampOf b)).refusal = none)
    (bad : decode b.payload = none) :
    (deliver c h b).error = some .inner ∧
    (deliver c h b).history.refused .inner =
      ((remember h (stampOf b) (replay c.increasing c.limit h.ref (stampOf b))).refused .inner).add
        (.exact 1) := by
  simp [deliver, refuse, ok, bad]

/-- A positive TTL with a non-UUIDv7 identifier or missing identifier fails closed as `.expired`
whenever the wall clock succeeds (matching `Basics.UUID.expired`). -/
theorem expiry_non_v7_refused (e : Envelope) (now : Nat) (id : Basics.UUID)
    (pos : e.attributes.ttl.val ≠ 0) (hid : e.attributes.id = some id)
    (nonV7 : id.isV7 = false) :
    expiry e (some now) = some .expired := by
  have hpos : 0 < e.attributes.ttl.val := Nat.pos_of_ne_zero pos
  simp [expiry, pos, hid, Basics.UUID.expired, hpos, nonV7]

/-- A positive TTL with a missing identifier fails closed as `.expired` on a valid wall clock. -/
theorem expiry_missing_id_refused (e : Envelope) (now : Nat)
    (pos : e.attributes.ttl.val ≠ 0) (hid : e.attributes.id = none) :
    expiry e (some now) = some .expired := by
  simp [expiry, pos, hid]

-- ProtectedTopic `.inner` counter & non-UUIDv7 expiry controls:
#guard
  let badId : Basics.UUID := ⟨0x000000014000, 0x8000000000000001⟩ -- version 4, not v7
  let env : Envelope :=
    { attributes := { kind := .publish, id := some badId, ttl := ⟨1000, by decide⟩ },
      metadataBytes := 0, payload := none }
  let envNoId : Envelope :=
    { attributes := { kind := .publish, id := none, ttl := ⟨1000, by decide⟩ },
      metadataBytes := 0, payload := none }
  !badId.isV7 && expiry env (some 0) == some .expired &&
    expiry envNoId (some 0) == some .expired &&
    let b : Block := { header := List.replicate 24 0, tag := 0, payload := [2, 9] }
    let out := deliver lrc85Base {} b
    out.error == some .inner && out.history.refused .inner == .exact 1

end UPProtocol.Safety
