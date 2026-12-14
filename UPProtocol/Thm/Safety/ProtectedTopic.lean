import UPProtocol.Spec.Safety.ProtectedTopic
import UPProtocol.Thm.Safety.Checksum

/-!
# Fault detection and application delivery

## Main definitions
`OctetTransit` binds a corrupted frame to an earlier successful encoding.

## Main theorems
`fault_refused` excludes delivery under this fault, independently of sender-slot state.

## up-spec References
* up-l1/wires/e2e/frame-checks-and-refusals.adoc `req~wire-e2e-decode-failure-advances~1`
* up-l1/wires/e2e-profile-v1/data-id-derivation.adoc `req~wire-e2e-data-id-profile-v1~2`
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
      1 ≤ c.limit ∧ c.limit ≤ 255 ∧ 32 + c.maxInner < 2^32 := by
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
            by_cases hId : ids = [c.dataId.toNat]
            · subst hId
              simp only [ne_eq, not_true_eq_false, ↓reduceIte, hOk, true_and]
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
  ((channel_ready_iff_ok c).mp ok).2.2.2.2.2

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
  simp [receive, preflight, Nat.not_lt.mpr bound, Nat.not_lt.mpr metaBound, metadata, source,
    Wires.E2E.member, Wires.E2E.required, name, channelPlan, publisherRelation, other]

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

/-- Passing the size gate bounds every inspected text field by the byte limit. -/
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
  · simp [receive, admitted, takeSample, fresh, protection, absent]
  · simp [receive, admitted, takeSample, fresh, protection, wrong]

/-- Wire acceptance is irreversible even if no application value can be produced. -/
theorem decode_failure_commits (c : Channel) (h : History) (b : Block)
    (ok : (replay c.increasing c.limit h.ref (stampOf b)).refusal = none)
    (bad : decode b.payload = none) :
    (deliver c h b).error = some .inner ∧
    (deliver c h b).history.ref = (replay c.increasing c.limit h.ref (stampOf b)).next := by
  simp [deliver, remember, ok, bad]

/-- Corrupt frames cannot acquire a slot or alter sender history. -/
theorem corrupt_before_lock (c : Channel) (h : History) (e : Envelope) (b : Block)
    (wall : Option Nat) (busy : Bool) (parsed : parseBlock e.outer = some b)
    (bad : crc (covered b) ≠ b.tag) :
    (receive c h e wall busy).value = none ∧ (receive c h e wall busy).history.ref = h.ref := by
  unfold receive takeSample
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
  unfold takeSample at ok
  repeat split at ok <;> try contradiction
  unfold deliver at ok
  dsimp only at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  · grind

/-- Any successful immediate receive went through outer admission and checksum judgment. -/
theorem accepted_checks (c : Channel) (h : History) (e : Envelope) (wall : Option Nat)
    (busy : Bool) (v : UInt8) (ok : (receive c h e wall busy).value = some v) :
    preflight c e = none ∧ expiry e wall = none ∧ protection c e = none ∧ busy = false ∧
      ∃ id b, expectedId c e = some id ∧ parseBlock e.outer = some b ∧
        checkBlock c.dataId id e.outer.size b = none ∧ decode b.payload = some v := by
  unfold receive takeSample at ok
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

/-- SS11. Failed encoding at five consumes exactly one value. A retry carries six. -/
theorem failed_five (s : Sender) (five : s.next = 5) :
    let failed := encode s [] false true
    let retried := encode failed.sender [] false false
    failed.block = none ∧ failed.error = some .encode ∧
      retried.block = some (sealBlock (header s.channel ⟨s.epoch.val, 6⟩ 0) []) ∧
      retried.sender.next = 7 := by
  simp [encode, five]

end UPProtocol.Safety
