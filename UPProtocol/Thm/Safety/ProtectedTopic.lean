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
* up-l1/wires/e2e-profile-v1/data-id-derivation.adoc `req~wire-e2e-data-id-profile-v1~1`
* safety/requirements/up-rust/up-l1/wires/e2e/sender-membership-checks.adoc
  `req~ssr-e2e-membership-check-order~1`
* safety/requirements/up-rust/up-l1/wires/e2e/sending-state-and-counters.adoc
  `req~ssr-e2e-counter-limit-refused~1`, `req~ssr-e2e-counter-per-encode~1`
-/

namespace UPProtocol.Safety

/-- Largest admitted inner payload plus framing always fits the unsigned extent. -/
theorem extent_fits (c : Channel) (ok : channelReady c = true) :
    32 + c.maxInner < 2^32 := by
  simp [channelReady] at ok
  grind

/-- Sending the maximum counter cannot wrap even if the encoder subsequently fails. -/
theorem final_counter (c : Channel) (epoch : Nat) (bs : List UInt8) (fail : Bool) :
    (encode c epoch (.ready (2^48 - 1)) bs false fail).sender = .exhausted := by
  simp [encode]
  split <;> rfl

/-- Every emitted block is sealed over the earlier application encoding. -/
theorem emitted_sealed (c : Channel) (epoch : Nat) (sender : Sender) (bs : List UInt8)
    (b : Block) (sent : (encode c epoch sender bs false false).block = some b) :
    b.payload = bs ∧ b.tag = crc (covered b) := by
  cases sender with
  | exhausted => contradiction
  | ready n =>
    simp only [encode, Bool.false_eq_true, ite_false] at sent
    split at sent
    · contradiction
    split at sent
    · contradiction
    cases sent
    exact ⟨rfl, rfl⟩

/-- Even a perfect frame cannot bypass the pre-substitution empty-authority gate. -/
theorem undeclared_precedes_ttl (c : Channel) (e : Envelope) (h : History)
    (empty : e.source.authority.isEmpty = true) (other : e.source ≠ c.source)
    (metadata : e.kind = .publish ∧ e.sink = none ∧ e.source.resource = c.resource ∧
      e.metadataBytes = e.outer.size ∧ validSource e.source = true)
    (bound : e.outer.size ≤ 32 + c.maxInner) :
    (receive c h e none false).error = some .undeclaredSource ∧
    (receive c h e none false).history.ref = h.ref := by
  rcases metadata with ⟨kind, sink, resource, extent, src⟩
  simp [receive, preflight, Nat.not_lt.mpr bound, kind, sink, resource, extent, src, empty, other]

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
  cases pre : preflight c e <;> cases ttl : expiry e wall <;>
    by_cases format : e.encoding = c.encoding <;>
      simp [receive, pre, takeSample, ttl, format, parsed, checkBlock, bad]

/-- One substituted covered octet is detected for any prior emission and any receiver. -/
theorem fault_refused (c : Channel) (h : History) (x : Transit) (wall : Option Nat)
    (busy : Bool) (fault : OctetTransit c x) :
    (receive c h x.received wall busy).value = none := by
  obtain ⟨_, sent, observed, emitted, parsed, kept, change⟩ := fault
  have tag := (emitted_sealed _ _ _ _ _ emitted).2
  have bad : crc (covered observed) ≠ observed.tag := by
    rw [kept, tag]
    exact Ne.symm (single_octet_detected _ _ change)
  exact (corrupt_before_lock c h x.received observed wall busy parsed bad).1

/-- Any successful immediate receive went through outer admission and checksum judgment. -/
theorem accepted_checks (c : Channel) (h : History) (e : Envelope) (wall : Option Nat)
    (busy : Bool) (v : UInt8) (ok : (receive c h e wall busy).value = some v) :
    preflight c e = none ∧ expiry e wall = none ∧ busy = false ∧
      ∃ b, parseBlock e.outer = some b ∧ checkBlock c e b = none ∧
        decode b.payload = some v := by
  unfold receive takeSample at ok
  repeat split at ok <;> try contradiction
  unfold deliver at ok
  dsimp only at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  · grind

end UPProtocol.Safety
