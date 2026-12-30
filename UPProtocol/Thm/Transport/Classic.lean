import Std.Data.String.ToNat
import UPProtocol.Spec.Transport.Bindings
import UPProtocol.Thm.Basics.UAttributes

/-!
# Classic validation, listeners and binding ambiguities

## Main definitions

* `Id.valid`, `Uri.render`, `hintUri`, `Message.valid`, `validate`, `providerReply`.
* `gate`, `send`, `complete`, `Pattern.valid`, `register`, `scan`, `dispatch`, `unregister`.
* `serviceName`, `iceCompatible`, `zenoh`, `cloud`, `CloudData`, `CloudInput`, `uncloudInput`,
  `mqtt`, `restoreTtl`, `restoreBody`.

## Main theorems

* `validated_body`, `ttl_tie`, `past_ttl`, `traceValid_eq_basics`, `raw_priority_rejected`,
  `raw_kind_rejected`, `canonical_status_round_trip`, `raw_status_representable`.
* `validation_first`, `handover_exact`, `handover_error_ambiguous`, `first_match`,
  `unregister_cancels`, `no_start_after`, `no_start_while_unregistered`.
* `canonical_ttl`, `mqtt_strings`, `empty_string_preserved`, `mqtt_string_three_way_round_trip`,
  `sink_property`, `remote_sinkless_out_of_range`, `remote_local_sink_out_of_range`,
  `emitted_forbidden_authority_refused`.
* `other_generations_free`, `concurrent_waits`, `outside_waits_for_marked`, `self_unregister_marks`,
  `mutual_self_unregister_completes`, `resume_removed_not_found`,
  `resume_outside_waits_for_old_gen`, `resume_completes_target_gen`,
  `mutual_self_unregister_resume_preserves_replacement`,
  `outside_pending_resume_preserves_replacement`
  (`dsn~utransport-unregisterlistener-no-self-wait~2`).
* `mqtt_packet_wire_ok`, `mqtt_wire_limits_out_of_range`, `mqtt_packet_limit_step4`,
  `mqtt_fixed_limit_precedes_packet_limit` (MQTT 5 fixed wire and negotiated packet limits).
* `configured_host_nonempty`, `configured_host_checked`, `emitted_segment_nonempty`,
  `checked_segments_nonempty`, `checked_segments_nonwildcard`, `gate_ignores_local_name`,
  `missing_host_refused`, `ipvfuture_binding_isolation` (binding-specific emission host checks).
* `cloud_round_trip`, `mqtt_round_trip` (receive inverses under `TextParser`, sharing
  `restoreBodyWith` and decimal grammar checks).
* `mqtt_filter_projection_checks`, `reconnect_session_absent`, `reconnect_session_present_mem`,
  `reconnect_a_to_b_reconciliation`, `reconnect_aligns_broker`, `offline_preserves_issued`,
  `register_checks_projection` (exact MQTT 5 Topic Filter projection and session state).

## up-spec References

* `basics/uattributes.adoc`
  * `def~umessage-send-validation-set~2`
* `basics/upriority.adoc`
  * `dsn~upriority-default-class~1`
* `basics/uri.adoc`
  * `def~uri-text-grammar~1`
  * `dsn~uri-path-mapping~4`
* `up-l1/utransport.adoc`
  * `dsn~utransport-send-refusal-order~1`
  * `dsn~utransport-send-refusal-order-in-domain-not-unrepresentable~1`
  * `dsn~utransport-send-handed-over~1`
  * `dsn~utransport-receive-least-recent~1`
  * `dsn~utransport-registerlistener-idempotent~2`
  * `dsn~utransport-unregisterlistener-error-notfound~2`
  * `dsn~utransport-unregisterlistener-stop-invoking-listeners~2`
  * `dsn~utransport-unregisterlistener-no-self-wait~2`
  * `dsn~utransport-unregisterlistener-completes-after-inflight~2`
* `up-l1/bindings/mqtt_5.adoc`
  * `dsn~up-transport-mqtt5-attributes-mapping~6`
  * `dsn~up-transport-mqtt5-property-presence-receipt~1`
  * `dsn~up-transport-mqtt5-permission-level-decimal~1`
  * `dsn~up-transport-mqtt5-commstatus-decimal~1`
  * `dsn~up-transport-mqtt5-content-type-receiver~1`
  * `dsn~up-transport-mqtt5-content-type-receiver-present-encoding-id~2`
  * `dsn~up-transport-mqtt5-e2e-topic-filter-publish~2`
  * `dsn~up-transport-mqtt5-e2e-topic-filter-directed~2`
  * `dsn~up-transport-mqtt5-d2d-topic-filter~1`
  * `dsn~up-transport-mqtt5-segment-authority-value~2`
  * `dsn~up-transport-mqtt5-segment-authority-wildcard~1`
  * `dsn~up-transport-mqtt5-segment-resource-wildcard~1`
  * `dsn~up-transport-mqtt5-ttl-receiver-expiry~1`
  * `req~up-transport-mqtt5-resubscribe~2`
* `up-l1/bindings/zenoh.adoc`
  * `dsn~up-transport-zenoh-key-expr~2`
  * `dsn~up-transport-zenoh-segment-authority-empty~1`
* `up-l1/bindings/cloudevents.adoc`
  * `dsn~ce-ttl-plevel-sender-range~1`
  * `dsn~ce-ttl-plevel-receiver-negative~1`
  * `dsn~cloudevents-uattributes-mapping-table~2`
* `up-l1/bindings/iceoryx2.adoc`
  * `dsn~up-transport-iceoryx2-service-name~2`
  * `dsn~up-transport-iceoryx2-uuri-encoding-authority~1`
-/

namespace UPProtocol.Transport

/-- Passing validation implies matching presence and a bounded identifier. -/
theorem validated_body (m : ValidMessage) :
    m.val.encoding.isSome = m.val.payload.isSome ∧ m.val.encoding.getD 0 ≤ 65535 := by
  have h := m.property
  simp [Message.valid, Message.bodyValid] at h
  exact h.2

/-- The exact TTL deadline is still eligible at any positive duration. -/
theorem ttl_tie (m : Message) : m.fresh (m.id.unix + m.ttl.getD 0) = true := by
  simp [Message.fresh, isWithinDeadline]

/-- All later observations of a positive TTL are expired. -/
theorem past_ttl (m : Message) (now : Nat) (pos : 0 < m.ttl.getD 0)
    (late : m.id.unix + m.ttl.getD 0 < now) : m.fresh now = false := by
  simp [Message.fresh, isWithinDeadline]
  omega

/-- Transport traceparent validation agrees identically with `UPProtocol.Basics.traceValue`
for every string (preserving the allowed empty string). -/
theorem traceValid_eq_basics (s : String) :
    traceValid s = (s.isEmpty || UPProtocol.Basics.traceValue s) := by
  simp [traceValid, UPProtocol.Basics.traceValueOptional,
    UPProtocol.Basics.traceValue_eq_knownPrefix, UPProtocol.Basics.traceValueKnownPrefix]

/-- Any out-of-domain raw numeric priority (such as `8` or `-1`, where
`UPProtocol.Basics.priorityInDomain rawPriority = false`) is rejected by
`decodeRawKindPriority?` before a typed transport `Message` can be constructed, regardless of
`rawKind`. See `raw_kind_rejected` for unrecognized raw kinds. -/
theorem raw_priority_rejected (rawKind rawPriority : Int32)
    (bad : UPProtocol.Basics.priorityInDomain rawPriority = false) :
    decodeRawKindPriority? rawKind rawPriority = none := by
  have hprio : priorityOfRaw? rawPriority = none := by
    unfold priorityOfRaw?
    repeat' first | rfl | split
    all_goals
      rename_i h
      simp [h, UPProtocol.Basics.priorityInDomain] at bad
  cases hk : UPProtocol.Basics.kind? rawKind <;> simp [decodeRawKindPriority?, hk, hprio]

/-- Any unrecognized raw message kind (`UPProtocol.Basics.kind? rawKind = none`, such as `5`) is
rejected by `decodeRawKindPriority?` regardless of `rawPriority`, even when `rawPriority` lies
inside `UPProtocol.Basics.priorityInDomain`. -/
theorem raw_kind_rejected (rawKind rawPriority : Int32)
    (bad : UPProtocol.Basics.kind? rawKind = none) :
    decodeRawKindPriority? rawKind rawPriority = none := by
  simp [decodeRawKindPriority?, bad]

/-- Every canonical `UCode` round-trips through its signed 32-bit wire status integer. -/
theorem canonical_status_round_trip (c : UCode) :
    codeOfStatus (statusOfCode c) = some c := by
  cases c <;> decide

namespace Classic

/-- Invalid input never reaches a mapping or produces a handover, even on a link failure. -/
theorem validation_first (c : Config) (m : Message) (ev : Handover) (bad : m.valid = false) :
    complete (send c m) ev = .error .validation := by
  simp [send, gate, bad, complete]

/-- A successful completion requires actual handover of the exact input message. -/
theorem handover_exact (c : Config) (m n : Message) (ev : Handover)
    (ok : complete (send c m) ev = .ok n) : ev = .transferred ∧ n = m ∧ gate c m = none := by
  cases e : gate c m <;> cases ev <;> simp_all [send, complete]

/-- Handover is necessary for success (`handover_exact`) but not sufficient: on an admitted
message (`gate c m = none`), pre-handover `.disconnected` fails with `.link` and post-handover
`.lostAck` fails with `.unacknowledged`, matching `UPProtocol.Basics.SendTrace.ReachableWith`
(`dsn~utransport-send-handed-over~1`). -/
theorem handover_error_ambiguous (c : Config) (m : Message) (admitted : gate c m = none) :
    complete (send c m) .disconnected = .error .link ∧
    complete (send c m) .lostAck = .error .unacknowledged ∧
    complete (send c m) .transferred = .ok m := by
  simp [send, admitted, complete]

/-- An undecodable leading packet cannot hide a valid later match. -/
theorem skip_malformed (p : Pattern) (a : Option String) (now : Nat)
    (xs : List (Option Message)) :
    scan p a now (none :: xs) = scan p a now xs := by rfl

/-- A fresh valid match wins against every later candidate. -/
theorem first_match (p : Pattern) (a : Option String) (now : Nat) (m : Message)
    (xs : List (Option Message)) (good : m.valid) (fresh : m.fresh now)
    (matchesFilter : p.accepts a m) :
    scan p a now (some m :: xs) = (some m,xs) := by
  simp [scan, good, fresh, matchesFilter]

/-- An identical valid repeat bypasses both admission limits. -/
theorem repeat_listener (s : Service) (k : Registration) (push : s.config.push)
    (valid : k.pattern.valid) (registered : k ∈ s.listeners) :
    register s k = (.ok,s) := by
  simp [register, push, valid, registered]

/-- Presence-aware tutorial fixture with UUIDv7 timestamp 1000 ms. -/
def publication : Message :=
  { id := ⟨0x03E87000,0x8000000000000001⟩, source := ⟨"device1",0x3BA,1,3,0x9876⟩
    kind := .publish }

/-- One non-expiring callback obligation. -/
def registration : Registration := ⟨⟨publication.source,none⟩,7⟩

/-- Registration and arrival, without dispatch. -/
def queued : Service :=
  let s : Service := { config := { mapping := .zenoh } }
  arrive (register s registration).2 (some publication) 1000

/-- For a specific method a valid source pattern works exactly at resource zero. -/
theorem method_filter (f u : Uri) (a : f.valid) (b : u.valid)
    (lo : 0 < u.resource) (hi : u.resource ≤ 32767) :
    (Pattern.mk f (some u)).valid = true ↔ f.resource = 0 := by
  simp [Pattern.valid, a, b]
  split <;> simp_all <;> omega

/-- An authority-targeted Publish filter `(source.resource >= 0x8000, some (authorityOnly auth))`
is valid whenever `source` and `authorityOnly auth` are valid and `auth` is non-empty, and
still rejects non-topic sources (`resource < 0x8000`) and non-authority-only `0xFFFF` sinks. -/
theorem publish_authority_sink_filter (f : Uri) (auth : String)
    (hf : f.valid) (ha : (authorityOnly auth).valid) (hne : auth ≠ "") :
    (Pattern.mk f (some (authorityOnly auth))).valid = true ↔ 32768 ≤ f.resource := by
  have hneB : auth.isEmpty = false := by
    cases h : auth.isEmpty with
    | false => rfl
    | true => exact absurd (String.isEmpty_iff.mp h) hne
  rw [Pattern.valid]
  simp only [hf, Option.all_some, ha, Option.map_some, Option.any_some, Bool.true_and]
  simp [authorityOnly, hneB]
  omega

#guard (Pattern.mk ⟨"a", 0x10AB, 1, 1, 0x8001⟩ (some (authorityOnly "b"))).valid
#guard (Pattern.mk ⟨"a", 0x10AB, 1, 1, 0x8001⟩ (some (authorityOnly "*"))).valid
#guard !(Pattern.mk ⟨"a", 0x10AB, 1, 1, 0x0001⟩ (some (authorityOnly "b"))).valid
#guard !(Pattern.mk ⟨"a", 0x10AB, 1, 1, 0x8001⟩ (some ⟨"b", 0x10AB, 1, 1, 0xFFFF⟩)).valid
#guard !(Pattern.mk ⟨"a", 0x10AB, 1, 1, 0x8001⟩ (some (authorityOnly ""))).valid

/-- When an earlier contractual pre-mapping refusal is configured, remote MQTT rejects a
missing destination with `.destination` before the intrinsic domain check. -/
theorem destination_precedes_domain (c : Config) (m : Message) (ok : m.valid)
    (remote : c.mapping = .mqttRemote) (contractual : c.rejectMissingRemoteSink = true)
    (missing : m.sink = none) :
    gate c m = some .destination := by
  simp [gate, ok, remote, contractual, missing]

/-- Without an earlier contractual refusal, a valid sinkless message lies outside
the D2D intrinsic domain and fails with `.domain` (`OutOfRange`) in both `gate` and `mqtt`. -/
theorem remote_sinkless_out_of_range (c : Config) (m : Message) (ok : m.valid)
    (remote : c.mapping = .mqttRemote) (noContract : c.rejectMissingRemoteSink = false)
    (missing : m.sink = none) :
    gate c m = some .domain ∧
      mqtt c.emissionName true m = .error .outOfRange := by
  simp [gate, mqtt, image, mqttDomain, mqttRemoteEligible, ok, remote, noContract, missing]

/-- A valid directed message with an empty original `sink.authority` lies outside
the D2D intrinsic domain and fails with `.domain` (`OutOfRange`) without local substitution. -/
theorem remote_local_sink_out_of_range (c : Config) (m : Message) (u : Uri) (ok : m.valid)
    (remote : c.mapping = .mqttRemote) (hs : m.sink = some u) (emptyAuth : u.authority = "") :
    gate c m = some .domain ∧
      mqtt c.emissionName true m = .error .outOfRange := by
  simp [gate, mqtt, image, mqttDomain, mqttRemoteEligible, ok, remote, hs, emptyAuth]

/-- Invalid filter pairs take precedence even if no such tuple could be registered. -/
theorem invalid_unregister (s : Service) (k : Registration) (caller : Option Nat)
    (push : s.config.push) (bad : k.pattern.valid = false) :
    unregister s k caller = (some .invalidArgument, s) := by
  simp [unregister, startUnregister, push, bad]

/-- `dsn~utransport-unregisterlistener-error-notfound~2` scopes NotFound to valid filter pairs:
an invalid pair that was never registered yields InvalidArgument, never NotFound. -/
theorem invalid_unknown_overlap :
    let k : Registration := ⟨⟨resourceAt publication.source,none⟩,1⟩
    let s : Service := { config := { mapping := .zenoh } }
    k.pattern.valid = false ∧ k ∉ s.listeners ∧
      (unregister s k none).1 = some .invalidArgument ∧
      (unregister s k none).1 ≠ some .notFound := by decide

/-- The valid-filter reading makes an unknown tuple unambiguously NotFound. -/
theorem valid_unknown (s : Service) (k : Registration) (caller : Option Nat)
    (push : s.config.push) (ok : k.pattern.valid) (unknown : k ∉ s.listeners) :
    unregister s k caller = (some .notFound, s) := by
  simp [unregister, startUnregister, push, ok, unknown]

private theorem capture_key (s : Service) (k : Registration) (g : Nat) (x : Option Nat) :
    (captureUnregister s k g x).key = k := rfl

private theorem capture_generation (s : Service) (k : Registration) (g : Nat) (x : Option Nat) :
    (captureUnregister s k g x).generation = g := rfl

/-- At start the exemption applies exactly to a live caller of this tuple and generation. -/
theorem capture_blocked (s : Service) (k : Registration) (g : Nat) (caller : Option Nat) :
    (captureUnregister s k g caller).blocked s =
      (s.running.any fun i => (i.key == k && i.generation == g) &&
        (!(s.running.any fun j => (j.key == k && j.generation == g) && some j.number == caller) ||
          (some i.number != caller && !s.unregistering.contains i.number))) := by
  cases caller with
  | none =>
    have empty : (s.running.any fun _ => false) = false := by simp [List.any_eq_false]
    simp [captureUnregister, PendingUnregister.blocked, empty]
  | some n =>
    cases h : (s.running.any fun j => j.key == k && j.generation == g && some j.number == some n)
      <;> simp only [captureUnregister, PendingUnregister.blocked, h] <;> simp

/-- Unregistration cancels every queued invocation of the ending generation, whether
or not completion must still wait. -/
theorem unregister_cancels (s : Service) (k : Registration) (caller : Option Nat)
    (push : s.config.push) (ok : k.pattern.valid) (listed : k ∈ s.listeners) (i : Invocation)
    (queued : i ∈ (unregister s k caller).2.owed) :
    ¬ (i.key = k ∧ some i.generation = generation s k) := by
  have lc : s.listeners.contains k = true := by simpa using listed
  unfold unregister startUnregister at queued
  simp only [push, ok, lc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at queued
  cases hg : generation s k with
  | none =>
    intro ⟨_, h2⟩
    cases h2
  | some g =>
    rw [hg] at queued
    simp only [resumeUnregister, capture_key, capture_generation] at queued
    simp only [lc, hg, beq_self_eq_true, Bool.and_self, ↓reduceIte] at queued
    intro ⟨h1, h2⟩
    have hgEq : i.generation = g := Option.some.inj h2
    cases hb : (captureUnregister s k g caller).blocked s <;>
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at queued <;>
      have := (List.mem_filter.mp queued).2 <;> simp [h1, hgEq] at this

/-- A running call of an earlier generation never blocks completion. For the current generation,
completion proceeds only when either no call of that generation is running, or the caller itself
is a live invocation of that generation and every running call of that generation is the caller or
already marked unregistering (`dsn~utransport-unregisterlistener-no-self-wait~2`). -/
theorem other_generations_free (s : Service) (k : Registration) (caller : Option Nat)
    (push : s.config.push) (ok : k.pattern.valid) (listed : k ∈ s.listeners)
    (free : ∀ i ∈ s.running, i.key = k → some i.generation = generation s k →
      (∃ c ∈ s.running, c.key = k ∧ some c.generation = generation s k ∧
        some c.number = caller) ∧
      (some i.number = caller ∨ i.number ∈ s.unregistering)) :
    (unregister s k caller).1 = some .ok := by
  have lc : s.listeners.contains k = true := by simpa using listed
  unfold unregister startUnregister
  simp only [push, ok, lc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases hg : generation s k with
  | none => rfl
  | some g =>
    simp only [resumeUnregister, capture_blocked, capture_key, capture_generation]
    simp only [lc, hg, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    have hno : (s.running.any fun i =>
        (i.key == k && i.generation == g) &&
          (!(s.running.any fun j => (j.key == k && j.generation == g) && some j.number == caller) ||
            (some i.number != caller && !s.unregistering.contains i.number))) = false := by
      cases hany : (s.running.any fun i =>
          (i.key == k && i.generation == g) &&
            (!(s.running.any fun j =>
                (j.key == k && j.generation == g) && some j.number == caller) ||
              (some i.number != caller && !s.unregistering.contains i.number))) with
      | false => rfl
      | true =>
        obtain ⟨i, mem, hi⟩ := List.any_eq_true.mp hany
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
          Bool.not_eq_true'] at hi
        obtain ⟨⟨c, hcMem, hcK, hcG, hcN⟩, hSelfOrMark⟩ :=
          free i mem hi.1.1 (by rw [hi.1.2, hg])
        have hcGen : c.generation = g := Option.some.inj (hcG.trans hg)
        have hIn : (s.running.any fun j =>
            (j.key == k && j.generation == g) && some j.number == caller) = true :=
          List.any_eq_true.mpr ⟨c, hcMem, by simp [hcK, hcGen, hcN]⟩
        rcases hi.2 with hNotIn | ⟨hNe, hNotMark⟩
        · simp [hIn] at hNotIn
        · rcases hSelfOrMark with h | h
          · exact absurd h hNe
          · simp [h] at hNotMark
    simp only [hno, Bool.false_eq_true, ↓reduceIte]

/-- A running call of the current generation delays completion whenever either the caller is an
outsider (not matching any live running call of that generation, even if the running call is
already marked unregistering) or the running call is neither the caller nor already marked
(`dsn~utransport-unregisterlistener-completes-after-inflight~2`). -/
theorem concurrent_waits (s : Service) (k : Registration) (caller : Option Nat)
    (push : s.config.push) (ok : k.pattern.valid) (listed : k ∈ s.listeners) (i : Invocation)
    (run : i ∈ s.running) (key : i.key = k) (gen : some i.generation = generation s k)
    (unexempt : (∀ c ∈ s.running, c.key = k → some c.generation = generation s k →
        some c.number ≠ caller) ∨ (some i.number ≠ caller ∧ i.number ∉ s.unregistering)) :
    (unregister s k caller).1 = none := by
  have lc : s.listeners.contains k = true := by simpa using listed
  unfold unregister startUnregister
  simp only [push, ok, lc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases hg : generation s k with
  | none => rw [hg] at gen; cases gen
  | some g =>
    have hig : i.generation = g := Option.some.inj (gen.trans hg)
    simp only [resumeUnregister, capture_blocked, capture_key, capture_generation]
    simp only [lc, hg, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    have hyes : (s.running.any fun j =>
        (j.key == k && j.generation == g) &&
          (!(s.running.any fun r => (r.key == k && r.generation == g) && some r.number == caller) ||
            (some j.number != caller && !s.unregistering.contains j.number))) = true := by
      rcases unexempt with hOut | ⟨hNe, hFresh⟩
      · have hInFalse : (s.running.any fun r =>
            (r.key == k && r.generation == g) && some r.number == caller) = false := by
          rw [List.any_eq_false]
          intro c hc
          simp only [Bool.and_eq_true, beq_iff_eq, not_and]
          intro hkg
          exact hOut c hc hkg.1 (by rw [hkg.2, hg])
        exact List.any_eq_true.mpr ⟨i, run, by simp [key, hig, hInFalse]⟩
      · exact List.any_eq_true.mpr ⟨i, run, by simp [key, hig, hNe, hFresh]⟩
    simp only [hyes, ↓reduceIte]

/-- An outside unregistration (`caller = none`) waits for every running call of the current
generation, including one already marked in `s.unregistering` (no freshness premise required;
`dsn~utransport-unregisterlistener-completes-after-inflight~2`). -/
theorem outside_waits_for_marked (s : Service) (k : Registration)
    (push : s.config.push) (ok : k.pattern.valid) (listed : k ∈ s.listeners) (i : Invocation)
    (run : i ∈ s.running) (key : i.key = k) (gen : some i.generation = generation s k) :
    (unregister s k none).1 = none :=
  concurrent_waits s k none push ok listed i run key gen (Or.inl fun _ _ _ _ => by simp)

/-- A waiting self-unregistration records its calling invocation, so a peer invocation of the
same registration that later unregisters does not wait for it. -/
theorem self_unregister_marks (s : Service) (k : Registration) (i : Invocation)
    (push : s.config.push) (ok : k.pattern.valid) (listed : k ∈ s.listeners)
    (run : i ∈ s.running) (key : i.key = k) (gen : some i.generation = generation s k) :
    i.number ∈ (unregister s k (some i.number)).2.unregistering := by
  have lc : s.listeners.contains k = true := by simpa using listed
  unfold unregister startUnregister
  simp only [push, ok, lc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases hg : generation s k with
  | none => rw [hg] at gen; cases gen
  | some g =>
    have hig : i.generation = g := Option.some.inj (gen.trans hg)
    simp only [resumeUnregister, capture_key, capture_generation]
    simp only [lc, hg, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    have origin : (captureUnregister s k g (some i.number)).caller = some i.number := by
      have inside : (s.running.any fun j =>
          j.key == k && j.generation == g && some j.number == some i.number) = true :=
        List.any_eq_true.mpr ⟨i, run, by simp [key, hig]⟩
      simp only [captureUnregister, inside, ↓reduceIte]
    cases (captureUnregister s k g (some i.number)).blocked s <;>
      simp only [Bool.false_eq_true, ↓reduceIte, origin, List.mem_append, List.mem_eraseDups,
      List.mem_map, List.mem_filter] <;> by_cases hm : i.number ∈ s.unregistering
    all_goals first | exact Or.inr hm | exact Or.inl ⟨i, ⟨run, by simp [key, hig, hm]⟩, rfl⟩

/-- The inside exemption survives its caller's return. Only running peers' current marks
matter once the caller has returned. An outside token requires complete drainage. -/
theorem captured_barrier_clear (s : Service) (p : PendingUnregister)
    (free : ∀ i ∈ s.running, i.key = p.key → i.generation = p.generation →
      p.caller.isSome ∧ (some i.number = p.caller ∨ i.number ∈ s.unregistering)) :
    p.blocked s = false := by
  rw [PendingUnregister.blocked, List.any_eq_false]
  intro i hi
  simp only [Bool.and_eq_true, beq_iff_eq, not_and]
  intro h
  obtain ⟨inside, exempt⟩ := free i hi h.1 h.2
  have hn : p.caller.isNone = false := by cases h : p.caller <;> simp_all
  rcases exempt with eq | mark
  · simp [hn, eq]
  · simp [hn, mark]

/-- A removed or replaced generation gives `NotFound` without changing any state once its
captured barrier clears (`dsn~utransport-unregisterlistener-error-notfound~2`). -/
theorem resume_removed_not_found (s : Service) (p : PendingUnregister)
    (gone : generation s p.key ≠ some p.generation)
    (unblocked : ∀ i ∈ s.running, i.key = p.key → i.generation = p.generation →
      p.caller.isSome ∧ (some i.number = p.caller ∨ i.number ∈ s.unregistering)) :
    resumeUnregister s p = (.done .notFound, s) := by
  simp [resumeUnregister, gone, captured_barrier_clear s p unblocked]

/-- Outside tokens wait even for marked calls in a removed or replaced generation
(`dsn~utransport-unregisterlistener-completes-after-inflight~2`). -/
theorem resume_outside_waits_for_old_gen (s : Service) (p : PendingUnregister)
    (outside : p.caller = none) (i : Invocation) (run : i ∈ s.running)
    (key : i.key = p.key) (gen : i.generation = p.generation) :
    (resumeUnregister s p).1 = .waiting p := by
  have wait : p.blocked s = true :=
    List.any_eq_true.mpr ⟨i, run, by simp [key, gen, outside]⟩
  simp [resumeUnregister, wait]

/-- Resume succeeds for the active captured generation when no peer blocks this origin. -/
theorem resume_completes_target_gen (s : Service) (p : PendingUnregister)
    (listed : p.key ∈ s.listeners) (genEq : generation s p.key = some p.generation)
    (unblocked : ∀ i ∈ s.running, i.key = p.key → i.generation = p.generation →
      p.caller.isSome ∧ (some i.number = p.caller ∨ i.number ∈ s.unregistering)) :
    (resumeUnregister s p).1 = .done .ok := by
  simp [resumeUnregister, listed, genEq, captured_barrier_clear s p unblocked]

/-- Two running callbacks of one registration that each unregister it never wait for each
other (`dsn~utransport-unregisterlistener-no-self-wait~2`): the first call waits for the second
callback, records itself, and the second callback's call then completes with Ok. See
`mutual_self_unregister_resume_preserves_replacement` for resuming the first waiting call with and
without intervening re-registration. -/
theorem mutual_self_unregister_completes :
    let a : Invocation := ⟨registration, 0, publication, 0⟩
    let b : Invocation := ⟨registration, 0, publication, 1⟩
    let s : Service := { (register { config := { mapping := .zenoh } } registration).2 with
                         running := [a, b] }
    let first := unregister s registration (some 0)
    let second := unregister first.2 registration (some 1)
    first.1 = none ∧ 0 ∈ first.2.unregistering ∧ second.1 = some .ok ∧
      registration ∉ second.2.listeners := by
  decide

/-- Resuming a waiting self-unregistration after a peer removed generation 0 resolves as `NotFound`
both without re-registration and after re-registering the tuple as generation 1, preserving the
replacement generation untouched (`dsn~utransport-unregisterlistener-error-notfound~2`,
`dsn~utransport-unregisterlistener-no-self-wait~2`). -/
theorem mutual_self_unregister_resume_preserves_replacement :
    let cfg : Config := { mapping := .mqttLocal, hostName := some "device1" }
    let ready := (register { config := cfg } registration).2
    let one := (dispatch (arrive ready (some publication) 1000) 1000).2
    let two := (dispatch (arrive one (some publication) 1000) 1000).2
    let first := startUnregister two registration (some 0)
    let p : PendingUnregister := ⟨registration, 0, some 0⟩
    let second := startUnregister first.2 registration (some 1)
    let withoutReReg := resumeUnregister second.2 p
    let reReg := (register second.2 registration).2
    let withReReg := resumeUnregister reReg p
    first.1 = .waiting p ∧ second.1 = .done .ok ∧
      withoutReReg.1 = .done .notFound ∧
      generation reReg registration = some 1 ∧
      withReReg = (.done .notFound, reReg) ∧
      generation withReReg.2 registration = some 1 := by
  decide +kernel

/-- An outside waiter on generation 0 continues waiting while callback 0 runs even after callback 0
self-unregisters and the tuple is re-registered as generation 1; once callback 0 returns, resuming
the outside waiter resolves as `NotFound` (both with and without re-registration) and preserves
generation 1 (`dsn~utransport-unregisterlistener-completes-after-inflight~2`,
`dsn~utransport-unregisterlistener-error-notfound~2`). -/
theorem outside_pending_resume_preserves_replacement :
    let cfg : Config := { mapping := .mqttLocal, hostName := some "device1" }
    let ready := (register { config := cfg } registration).2
    let one := (dispatch (arrive ready (some publication) 1000) 1000).2
    let outStart := startUnregister one registration none
    let p : PendingUnregister := ⟨registration, 0, none⟩
    let selfDone := startUnregister outStart.2 registration (some 0)
    let reReg := (register selfDone.2 registration).2
    let stillWait := resumeUnregister reReg p
    let afterRetReReg := resumeUnregister (returned reReg 0) p
    let afterRetNoReReg := resumeUnregister (returned selfDone.2 0) p
    let normalDone := resumeUnregister (returned outStart.2 0) p
    outStart.1 = .waiting p ∧ selfDone.1 = .done .ok ∧
      stillWait.1 = .waiting p ∧
      afterRetReReg = (.done .notFound, returned reReg 0) ∧
      generation afterRetReReg.2 registration = some 1 ∧
      afterRetNoReReg = (.done .notFound, returned selfDone.2 0) ∧
      normalDone.1 = .done .ok ∧ registration ∉ normalDone.2.listeners := by
  decide +kernel

/-- Outside drain regression (T01): callback 0 unregisters while 1 runs (marked and waiting);
1 returns; an outside caller still waits while marked 0 is running; 0 returns (clearing the mark);
then the outside caller completes with `Ok`. An earlier-generation running call does not block. -/
theorem outside_drains_marked_and_old_gen_free :
    let a : Invocation := ⟨registration, 0, publication, 0⟩
    let b : Invocation := ⟨registration, 0, publication, 1⟩
    let s0 : Service := { (register { config := { mapping := .zenoh } } registration).2 with
                          running := [a, b] }
    let u0 := unregister s0 registration (some 0)
    let afterB := returned u0.2 1
    let outStillWait := unregister afterB registration none
    let afterA := returned outStillWait.2 0
    let outDone := unregister afterA registration none
    let reReg := (register outDone.2 registration).2
    let oldRunning : Service := { reReg with running := [a] }
    u0.1 = none ∧ 0 ∈ u0.2.unregistering ∧
      outStillWait.1 = none ∧ 0 ∉ afterA.unregistering ∧
      outDone.1 = some .ok ∧ registration ∉ outDone.2.listeners ∧
      (unregister oldRunning registration none).1 = some .ok := by
  decide

private theorem lookup_removed (l : List (Registration × Nat)) (k : Registration) :
    (l.filter (·.1 != k)).lookup k = none := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x.1 = k
    · simp [h, ih]
    · have keep : (x.1 != k) = true := by simp [h]
      have ne : (k == x.1) = false := by simp; exact fun e => h e.symm
      simp only [List.filter_cons, keep, ↓reduceIte]
      cases x with
      | mk a b => simp only [List.lookup] at ne ⊢; rw [ne]; exact ih

/-- A started call belongs to the current generation of an active registration. -/
theorem dispatch_current (t : Service) (now : Nat) (i : Invocation)
    (h : (dispatch t now).1 = some i) : generation t i.key = some i.generation := by
  unfold dispatch at h
  split at h
  · simp at h
  · split at h
    · rename_i c
      simp only [Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true, beq_iff_eq] at c
      exact c.1.1.2
    · simp at h

/-- A successful unregistration removes the tuple's current generation. -/
theorem unregister_removes (s : Service) (k : Registration) (caller : Option Nat)
    (done : (unregister s k caller).1 = some .ok) :
    generation (unregister s k caller).2 k = none := by
  unfold unregister startUnregister at done ⊢
  cases h1 : s.config.push with
  | false => rw [h1] at done; simp at done
  | true =>
    rw [h1] at done
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at done ⊢
    cases h2 : k.pattern.valid with
    | false => rw [h2] at done; simp at done
    | true =>
      rw [h2] at done
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at done ⊢
      cases h3 : s.listeners.contains k with
      | false => rw [h3] at done; simp at done
      | true =>
        rw [h3] at done
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at done ⊢
        cases hg : generation s k with
        | none => exact lookup_removed _ _
        | some g =>
          rw [hg] at done
          simp only [resumeUnregister, capture_blocked, capture_key, capture_generation] at done ⊢
          simp only [h3, hg, beq_self_eq_true, Bool.and_self, ↓reduceIte] at done ⊢
          cases h4 : (s.running.any fun i =>
              (i.key == k && i.generation == g) &&
                (!(s.running.any fun j =>
                    (j.key == k && j.generation == g) && some j.number == caller) ||
                  (some i.number != caller && !s.unregistering.contains i.number))) with
          | true => rw [h4] at done; simp at done
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact lookup_removed _ _

/-- Immediately after a successful unregistration, `dispatch` cannot start any invocation for that
tuple because unregistration removes the tuple's current generation. See
`no_start_while_unregistered` for arbitrary histories without re-registering `k`. -/
theorem no_start_after (s : Service) (k : Registration) (caller : Option Nat) (now : Nat)
    (done : (unregister s k caller).1 = some .ok) (i : Invocation)
    (started : (dispatch (unregister s k caller).2 now).1 = some i) : i.key ≠ k := by
  intro hk
  have g := dispatch_current _ now i started
  rw [hk, unregister_removes s k caller done] at g
  simp at g

private theorem lookup_filter_none (l : List (Registration × Nat)) (k j : Registration)
    (h : l.lookup k = none) : (l.filter (·.1 != j)).lookup k = none := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | mk a b =>
      simp only [List.lookup] at h
      split at h
      · cases h
      · rename_i hne
        simp only [List.filter_cons]
        split
        · simp only [List.lookup, hne]
          exact ih h
        · exact ih h

/-- Single service transition that does not re-register tuple `k`. -/
inductive UnregisteredStep (k : Registration) : Service → Service → Prop where
  /-- Packet arrival. -/
  | arrive (s : Service) (pdu : Option Message) (now : Nat) :
      UnregisteredStep k s (Classic.arrive s pdu now)
  /-- Callback dispatch. -/
  | dispatch (s : Service) (now : Nat) :
      UnregisteredStep k s (Classic.dispatch s now).2
  /-- Callback return. -/
  | returned (s : Service) (id : Nat) :
      UnregisteredStep k s (Classic.returned s id)
  /-- Pull receive. -/
  | receive (s : Service) (p : Pattern) (now : Nat) :
      UnregisteredStep k s (Classic.receive s p now).2
  /-- Registering any distinct tuple `k' ≠ k`. -/
  | registerOther (s : Service) (k' : Registration) (ne : k' ≠ k) :
      UnregisteredStep k s (Classic.register s k').2
  /-- Starting any unregistration. -/
  | startUnreg (s : Service) (k' : Registration) (caller : Option Nat) :
      UnregisteredStep k s (Classic.startUnregister s k' caller).2
  /-- Resuming any pending unregistration. -/
  | resumeUnreg (s : Service) (p : PendingUnregister) :
      UnregisteredStep k s (Classic.resumeUnregister s p).2

/-- Finite sequence of service transitions without re-registering tuple `k`. -/
inductive UnregisteredTrace (k : Registration) : Service → Service → Prop where
  /-- Zero steps. -/
  | refl (s : Service) : UnregisteredTrace k s s
  /-- One step followed by a trace. -/
  | tail {s t u : Service} :
      UnregisteredTrace k s t → UnregisteredStep k t u → UnregisteredTrace k s u

private theorem resumeUnregister_preserves_none (s : Service) (p : PendingUnregister)
    (k : Registration) (h : generation s k = none) :
    generation (resumeUnregister s p).2 k = none := by
  unfold resumeUnregister
  dsimp only
  cases (s.listeners.contains p.key && (generation s p.key == some p.generation)) <;>
    cases p.blocked s <;> first | exact h | exact lookup_filter_none _ _ _ h

private theorem unregisteredStep_preserves_none {k : Registration} {s t : Service}
    (step : UnregisteredStep k s t) (h : generation s k = none) : generation t k = none := by
  cases step with
  | arrive _ _ => exact h
  | dispatch now =>
    unfold Classic.dispatch
    cases s.owed with
    | nil => exact h
    | cons _ _ =>
      dsimp only
      split <;> exact h
  | returned _ => exact h
  | receive p now =>
    unfold Classic.receive
    repeat' first | exact h | split
  | registerOther k' ne =>
    unfold Classic.register
    dsimp only
    cases s.config.push with
    | false => exact h
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases k'.pattern.valid with
      | false => exact h
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases s.listeners.contains k' with
        | true => exact h
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases (decide (s.listeners.length ≥ s.config.limit) ||
              decide ((s.listeners.filter (·.pattern == k'.pattern)).length ≥
                s.config.perPattern)) with
          | true => exact h
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases patternDenied s.config k'.pattern with
            | true => exact h
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have bne : (k == k') = false := beq_eq_false_iff_ne.mpr ne.symm
              cases s.config.supportsPattern k'.pattern with
              | false => exact h
              | true => simpa [generation, List.lookup, bne] using h
  | startUnreg k' caller =>
    unfold Classic.startUnregister
    cases s.config.push with
    | false => exact h
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases k'.pattern.valid with
      | false => exact h
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases s.listeners.contains k' with
        | false => exact h
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases generation s k' with
          | none => exact lookup_filter_none _ _ _ h
          | some g => exact resumeUnregister_preserves_none s (captureUnregister s k' g caller) k h
  | resumeUnreg p => exact resumeUnregister_preserves_none s p k h

private theorem unregisteredTrace_preserves_none {k : Registration} {s t : Service}
    (trace : UnregisteredTrace k s t) (h0 : generation s k = none) :
    generation t k = none := by
  induction trace with
  | refl => exact h0
  | tail _ step ih => exact unregisteredStep_preserves_none step ih

/-- Across any finite sequence of arrivals, dispatches, returns, receives, unregistrations and
registrations of other tuples after a successful unregistration of `k`, `k` has no active
generation and `dispatch` can never start a callback for `k`
(`dsn~utransport-unregisterlistener-stop-invoking-listeners~2`). -/
theorem no_start_while_unregistered (s t : Service) (k : Registration) (caller : Option Nat)
    (now : Nat) (done : (unregister s k caller).1 = some .ok)
    (trace : UnregisteredTrace k (unregister s k caller).2 t) (i : Invocation)
    (started : (dispatch t now).1 = some i) : i.key ≠ k := by
  have hNone : generation t k = none :=
    unregisteredTrace_preserves_none trace (unregister_removes s k caller done)
  intro hk
  have g := dispatch_current t now i started
  rw [hk, hNone] at g
  simp at g

/-- The implicit bridge omits a zero TTL regardless of its original presence. -/
theorem proto_zero_omitted (m : Message) (zero : ttlAccessor m.ttl = 0) :
    cloudProto m = cloud { m with ttl := none } := by simp [cloudProto,zero,implicitTtl]

/-- Content type follows payload presence independently of its size and encoding. -/
theorem cloud_content (m : Message) (e : CloudEvent) (ok : cloud m = .ok e) :
    e.strings.lookup "datacontenttype" = m.payload.map (fun _ => "application/octet-stream") := by
  unfold cloud at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases ok
  cases h : m.payload with
  | some bs => simp [property]
  | none =>
    simp [property]
    rintro a b (⟨_, rfl⟩|⟨_, rfl⟩|⟨_, rfl⟩|⟨_, rfl⟩|⟨_, rfl⟩) <;> decide

/-- Canonicalizing zero to omission permits a lossless TTL accessor round trip. -/
theorem canonical_ttl (x : Option Nat) (canonical : x ≠ some 0) :
    (if ttlAccessor x == 0 then none else some (ttlAccessor x)) = x := by
  cases x <;> simp_all [ttlAccessor]

/-- Present empty `trace` metadata is preserved distinctly from absent `trace` on
a valid Publish packet. -/
theorem empty_string_preserved :
    publication.valid = true ∧ { publication with trace := some "" }.valid = true ∧
    publication ≠ { publication with trace := some "" } ∧
    (mqtt "local" false publication).toOption.isSome ∧
    (mqtt "local" false { publication with trace := some "" }).toOption.isSome ∧
    (mqtt "local" false publication).toOption ≠
      (mqtt "local" false { publication with trace := some "" }).toOption := by decide +kernel

private theorem lookup_property (a b : String) (v : Option String) :
    (property a v).lookup b = if b = a then v else none := by
  by_cases h : b = a <;> cases v <;> simp [property,List.lookup_cons,h]
  rw [beq_eq_false_iff_ne.mpr h]

/-- MQTT 5 properties preserve `token` (`10`) and `traceparent` (`11`) verbatim for
all three presence states (`none`, `some ""`, `some s`). -/
theorem mqtt_strings (m : Message) :
    (properties m).lookup "10" = m.token ∧ (properties m).lookup "11" = m.trace := by
  simp [properties, List.lookup_cons, List.lookup_append, lookup_property]

private theorem filter_property_ne {α : Type} (k key : String) (v : Option α) (ne : k ≠ key) :
    (property k v).filter (·.1 == key) = [] := by
  cases v <;> simp [property, beq_false_of_ne ne]

private theorem filter_property_eq {α : Type} (k : String) (v : Option α) :
    (property k v).filter (·.1 == k) = property k v := by
  cases v <;> simp [property]

/-- Reconstructing properties `"10"` and `"11"` distinguishes absent, present-empty,
and present-nonempty strings for every `Message`. -/
theorem mqtt_string_three_way_round_trip (m : Message) :
    restoreOptionalString (properties m) "10" = some m.token ∧
    restoreOptionalString (properties m) "11" = some m.trace := by
  constructor
  · unfold restoreOptionalString properties
    simp only [List.filter_append, List.filter_cons, List.filter_nil]
    rw [filter_property_ne "4" "10" _ (by decide),
      filter_property_ne "5" "10" _ (by decide),
      filter_property_ne "6" "10" _ (by decide),
      filter_property_ne "7" "10" _ (by decide),
      filter_property_ne "8" "10" _ (by decide),
      filter_property_eq "10",
      filter_property_ne "11" "10" _ (by decide)]
    cases m.token <;> simp [property]
  · unfold restoreOptionalString properties
    simp only [List.filter_append, List.filter_cons, List.filter_nil]
    rw [filter_property_ne "4" "11" _ (by decide),
      filter_property_ne "5" "11" _ (by decide),
      filter_property_ne "6" "11" _ (by decide),
      filter_property_ne "7" "11" _ (by decide),
      filter_property_ne "8" "11" _ (by decide),
      filter_property_ne "10" "11" _ (by decide),
      filter_property_eq "11"]
    cases m.trace <;> simp [property]

/-- Signed raw `commstatus` values outside `0..16` (including `17` and `-1`) are
representable on valid `RpcResponse` messages and preserved verbatim through CloudEvents
and MQTT 5 projections, while `providerReply` rejects non-canonical codes. -/
theorem raw_status_representable :
    let req : Message :=
      { id := ⟨0x03E87000, 0x8000000000000011⟩
        source := ⟨"client", 1, 1, 1, 0⟩
        sink := some ⟨"service", 3, 1, 1, 7⟩
        kind := .request, priority := .cs4, ttl := some 500 }
    let r17 : Message :=
      { id := ⟨0x044C7000, 0x8000000000000012⟩
        source := ⟨"service", 3, 1, 1, 7⟩
        sink := some ⟨"client", 1, 1, 1, 0⟩
        kind := .response, priority := .cs4, ttl := some 500
        requestId := some req.id, status := some (17 : Int32) }
    let rNeg : Message := { r17 with status := some (-1 : Int32) }
    r17.valid = true ∧ rNeg.valid = true ∧
    r17.status = some (17 : Int32) ∧ rNeg.status = some (-1 : Int32) ∧
    r17.effectiveStatus = none ∧ rNeg.effectiveStatus = none ∧
    providerReply req r17 = false ∧ providerReply req rNeg = false ∧
    (cloud r17).toOption.bind (·.integers.lookup "commstatus") = some 17 ∧
    (cloud rNeg).toOption.bind (·.integers.lookup "commstatus") = some (-1) ∧
    (mqtt "local" false r17).toOption.bind (·.properties.lookup "8") = some "17" ∧
    (mqtt "local" false rNeg).toOption.bind (·.properties.lookup "8") = some "-1" := by
  decide +kernel

/-- MQTT property 4 encodes exactly the supplied sink. -/
theorem sink_property (m : Message) :
    (properties m).lookup "4" = m.sink.map Uri.render := by
  cases h : m.sink with
  | some u => simp [properties, property, h]; rfl
  | none =>
    simp [properties, property, h]
    rintro a b (⟨_, rfl⟩|⟨_, rfl⟩|⟨_, rfl⟩|⟨_, rfl⟩|⟨_, rfl⟩|⟨_, rfl⟩) <;> decide

/-- Packet construction succeeds only inside the shared domain test. -/
theorem mqtt_domain (name : String) (remote : Bool) (m : Message) (p : Packet)
    (ok : mqtt name remote m = .ok p) : mqttDomain name remote m := by
  unfold mqtt at ok
  split at ok
  · cases ok
  · split at ok
    · cases ok
    · simp_all

/-- The local MQTT gate uses the same domain test as packet construction. -/
theorem gate_mqtt_domain (c : Config) (m : Message) (local_ : c.mapping = .mqttLocal)
    (ok : gate c m = none) : mqttDomain c.emissionName false m := by
  unfold gate at ok
  simp only [local_] at ok
  split at ok
  · cases ok
  · split at ok
    · cases ok
    · split at ok
      · cases ok
      · rename_i _ _ h
        simpa [image] using h

/-- The remote MQTT gate uses the same D2D domain test as packet
construction, guaranteeing original sink eligibility. -/
theorem gate_mqtt_remote_domain (c : Config) (m : Message) (remote : c.mapping = .mqttRemote)
    (ok : gate c m = none) :
    mqttDomain c.emissionName true m = true ∧ mqttRemoteEligible m = true := by
  unfold gate at ok
  simp only [remote] at ok
  split at ok
  · cases ok
  · split at ok
    · cases ok
    · split at ok
      · cases ok
      · rename_i _ _ h
        have hd : mqttDomain c.emissionName true m = true := by simpa [image] using h
        refine ⟨hd, ?_⟩
        simp only [mqttDomain, Bool.and_eq_true, Bool.or_eq_true] at hd
        simpa using hd.1.1.1

/-- Given a valid message on `mqttLocal` that fails the local `mqttDomain` check, the gate refuses
it with `.domain` after validation and `mqtt` returns `OutOfRange`. See
`emitted_forbidden_authority_refused` for deriving the `mqttDomain` failure directly from an
emitted authority segment carrying an MQTT 5 topic-forbidden character (covering both in-vehicle
and off-vehicle D2D mappings, while leaving non-emitted in-vehicle Publish sinks unaffected). -/
theorem forbidden_authority_refused (c : Config) (m : Message) (ok : m.valid)
    (local_ : c.mapping = .mqttLocal) (bad : mqttDomain c.emissionName false m = false) :
    gate c m = some .domain ∧ (match mqtt c.emissionName false m with
      | .error code => some code
      | .ok _ => none) = some .outOfRange := by
  constructor
  · simp [gate, ok, local_, image, bad]
  · simp [mqtt, ok, bad]

/-- A valid message whose emitted MQTT 5 authority segment (`a ∈ mqttAuthorities`) contains a
topic-forbidden character (`+`, `#`, `/`, `NUL` — for example RFC 3986 IPvFuture `[v1.a+b]`) fails
`mqttDomain` and, whenever no earlier contractual pre-mapping refusal applies, is refused by `gate`
with `.domain` (`OutOfRange`) and by `mqtt` with `.error .outOfRange`
(`dsn~up-transport-mqtt5-segment-authority-value~2`, `dsn~utransport-send-refusal-order~1`). -/
theorem emitted_forbidden_authority_refused (c : Config) (remote : Bool) (m : Message)
    (ok : m.valid)
    (hmap : c.mapping = if remote then .mqttRemote else .mqttLocal)
    (noEarly : (c.mapping == .mqttRemote && c.rejectMissingRemoteSink && m.sink.isNone) = false)
    (a : String) (hmem : a ∈ mqttAuthorities c.emissionName remote m)
    (hforb : a.toList.any mqttForbidden = true) :
    gate c m = some .domain ∧ mqtt c.emissionName remote m = .error .outOfRange := by
  have hall : ((mqttAuthorities c.emissionName remote m).all
      (fun s => !s.toList.any mqttForbidden)) = false := by
    rw [List.all_eq_false]
    exact ⟨a, hmem, by simp [hforb]⟩
  have hdom : mqttDomain c.emissionName remote m = false := by
    simp [mqttDomain, hall]
  have hImg : image c.mapping m c.emissionName = false := by
    cases remote <;> simp [hmap, image, hdom]
  constructor
  · unfold gate
    simp [ok, noEarly, hImg]
  · simp [mqtt, ok, hdom]

/-- An absent priority maps to the effective CS1 class, DATA_LOW. -/
theorem zenoh_default_class :
    zenohPriority .unspecified = zenohPriority .cs1 ∧ zenohPriority .cs1 = "DATA_LOW" := by
  decide

/-- The class depends only on the effective priority. -/
theorem zenoh_effective (p : UPriority) :
    zenohPriority (effectivePriority p) = zenohPriority p := by
  cases p <;> rfl

/-- The Zenoh class is fixed by the effective priority, while the attachment keeps the
original metadata, including an unspecified priority field. -/
theorem zenoh_priority_metadata (enc : Message → Bytes) (name : String) (m : Message)
    (res : Resource) (ok : zenoh enc name m = some res) :
    res.priority = zenohPriority (effectivePriority m.priority) ∧
      res.attachment = 1 :: enc { m with payload := none } := by
  unfold zenoh at ok
  split at ok
  · cases ok
  · dsimp only at ok
    split at ok
    · cases ok
    · cases ok
      exact ⟨(zenoh_effective _).symm, rfl⟩

/-- Every packet the MQTT mapping constructs respects the fixed MQTT 5 wire limits of the
whole PUBLISH (`dsn~up-transport-mqtt5-attributes-mapping~6`): each mapped User Property and the
Topic Name are MQTT 5 UTF-8 Encoded Strings and the Remaining Length is within `268,435,455`. -/
theorem mqtt_packet_wire_ok (name : String) (remote : Bool) (m : Message) (p : Packet)
    (ok : mqtt name remote m = .ok p) :
    mqttStringOk p.target ∧ p.properties.all (fun q => mqttStringOk q.1 && mqttStringOk q.2) ∧
      mqttRemainingLength name remote m ≤ 268435455 := by
  have hd := mqtt_domain name remote m p ok
  unfold mqtt at ok
  split at ok; · cases ok
  split at ok; · cases ok
  cases ok
  simp only [mqttDomain, mqttWireOk, Bool.and_eq_true, decide_eq_true_eq] at hd
  exact ⟨hd.2.1.1.1.1, hd.2.1.1.1.2, hd.2.2⟩

/-- A valid message violating a fixed MQTT 5 wire limit (for example a `token` containing
`U+0000` or longer than `65,535` bytes) lies outside the intrinsic domain: the gate refuses it at
step 3 with the domain refusal (`OutOfRange`) and the mapping constructs no packet. -/
theorem mqtt_wire_limits_out_of_range (c : Config) (m : Message) (ok : m.valid)
    (local_ : c.mapping = .mqttLocal) (bad : mqttWireOk c.emissionName false m = false) :
    gate c m = some .domain ∧ mqtt c.emissionName false m = .error .outOfRange := by
  have hd : mqttDomain c.emissionName false m = false := by simp [mqttDomain, bad]
  exact ⟨by simp [gate, ok, local_, image, hd], by simp [mqtt, ok, hd]⟩

/-- After validation, any earlier contractual check, intrinsic MQTT domain checks and sender
authorization pass, a message whose total encoded QoS 0 packet size (`mqttPacketSize`) exceeds
the broker-negotiated `maxPacketBytes` ceiling fails at Classic step 4 with `.negotiated`
(`ResourceExhausted`), independently of payload `maxBytes`
(`dsn~up-transport-mqtt5-attributes-mapping~6`, `dsn~utransport-send-refusal-order~1`). -/
theorem mqtt_packet_limit_step4 (c : Config) (remote : Bool) (m : Message) (lim : Nat)
    (ok : m.valid)
    (hmap : c.mapping = if remote then .mqttRemote else .mqttLocal)
    (noEarly : (c.mapping == .mqttRemote && c.rejectMissingRemoteSink && m.sink.isNone) = false)
    (inDom : mqttDomain c.emissionName remote m = true)
    (authOk : c.senders.any
      (fun names => !names.contains (resolveAuthority c m.source.authority)) = false)
    (hlim : c.maxPacketBytes = some lim)
    (over : mqttPacketSize c.emissionName remote m > lim) :
    gate c m = some .negotiated := by
  have hImg : image c.mapping m c.emissionName = true := by
    cases remote <;> simp [hmap, image, inDom]
  have hExc : exceedsMqttPacketLimit c m = true := by
    cases remote
    · simp only [Bool.false_eq_true, ↓reduceIte] at hmap
      simp [exceedsMqttPacketLimit, hmap, hlim, over]
    · simp only [↓reduceIte] at hmap
      simp [exceedsMqttPacketLimit, hmap, hlim, over]
  unfold gate
  simp only [ok, noEarly, hImg, authOk, hExc, Bool.not_true, Bool.false_eq_true, Bool.or_true,
    ↓reduceIte]

/-- Fixed MQTT 5 wire limits (`mqttWireOk`) remain intrinsic at step 3 and take precedence over any
smaller broker-negotiated `maxPacketBytes` limit at step 4. -/
theorem mqtt_fixed_limit_precedes_packet_limit (c : Config) (remote : Bool) (m : Message)
    (ok : m.valid)
    (hmap : c.mapping = if remote then .mqttRemote else .mqttLocal)
    (noEarly : (c.mapping == .mqttRemote && c.rejectMissingRemoteSink && m.sink.isNone) = false)
    (badWire : mqttWireOk c.emissionName remote m = false) :
    gate c m = some .domain := by
  have hdom : mqttDomain c.emissionName remote m = false := by simp [mqttDomain, badWire]
  have hImg : image c.mapping m c.emissionName = false := by
    cases remote <;> simp [hmap, image, hdom]
  unfold gate
  simp [ok, noEarly, hImg]

/-- Every binding-checked emission host for a segmented mapping is a valid concrete UUri authority
(`hostNameOk`). -/
theorem hostNameOkFor_implies_hostNameOk (p : Mapping) (s : String)
    (seg : p.segmented = true) (ok : hostNameOkFor p s = true) :
    hostNameOk s = true := by
  cases p with
  | cloudEvents => simp [Mapping.segmented] at seg
  | mqttLocal | mqttRemote =>
    simp only [hostNameOkFor, mqttHostOk, Bool.and_eq_true] at ok
    exact ok.1.1
  | zenoh | iceoryx =>
    simpa [hostNameOkFor] using ok

/-- Setup with a segmented mapping supplies a binding-checked emission host (`hostNameOkFor`). -/
theorem configured_host_checked (c d : Config) (ok : configure c = some d)
    (seg : d.mapping.segmented = true) : hostNameOkFor d.mapping d.emissionName = true := by
  simp only [configure, Option.guard] at ok
  split at ok
  · rename_i h
    cases ok
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    rcases h.2 with h2 | h2
    · simp [seg] at h2
    · cases hn : c.hostName with
      | none => simp [hn] at h2
      | some n => simpa [Config.emissionName, hn] using h2
  · cases ok

/-- Setup with a segmented mapping supplies a checked, non-empty concrete UUri emission host. -/
theorem configured_host_nonempty (c d : Config) (ok : configure c = some d)
    (seg : d.mapping.segmented = true) : hostNameOk d.emissionName = true :=
  hostNameOkFor_implies_hostNameOk d.mapping d.emissionName seg
    (configured_host_checked c d ok seg)

/-- With a checked emission host, substitution never produces an empty authority segment. -/
theorem emitted_segment_nonempty (name : String) (u : Uri) (ok : hostNameOk name = true) :
    (if u.authority.isEmpty then name else u.authority).isEmpty = false := by
  simp only [hostNameOk, Bool.and_eq_true, Bool.not_eq_true'] at ok
  split
  · exact ok.1.1
  · rename_i h; simpa using h

/-- Under `substitutionOk`, each member of `substitutedAddresses p m` has a nonempty emitted
authority. The original remote MQTT sink is outside this list and must separately pass
`mqttRemoteEligible`. See `checked_segments_nonwildcard` for the additional wildcard premise. -/
theorem checked_segments_nonempty (p : Mapping) (name : String) (m : Message)
    (ok : substitutionOk p name m = true) :
    ∀ u ∈ substitutedAddresses p m, (emitted name u).isEmpty = false := by
  intro u hu
  have h := List.all_eq_true.mp ok u hu
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at h
  unfold emitted
  rcases h with hNonEmpty | hHost
  · simp [hNonEmpty]
  · cases p with
    | cloudEvents => simp [substitutedAddresses] at hu
    | mqttLocal | mqttRemote | zenoh | iceoryx =>
      exact emitted_segment_nonempty name u
        (hostNameOkFor_implies_hostNameOk _ name rfl hHost)

/-- Under `substitutionOk`, a member of `substitutedAddresses p m` with non-wildcard
authority produces a segment that is neither empty nor `"*"`. -/
theorem checked_segments_nonwildcard (p : Mapping) (name : String) (m : Message)
    (ok : substitutionOk p name m = true) :
    ∀ u ∈ substitutedAddresses p m, u.authority ≠ "*" →
      (emitted name u).isEmpty = false ∧ emitted name u ≠ "*" := by
  intro u hu hnw
  have hNonEmpty := checked_segments_nonempty p name m ok u hu
  refine ⟨hNonEmpty, ?_⟩
  have h := List.all_eq_true.mp ok u hu
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at h
  unfold emitted
  split
  · rename_i hemp
    rcases h with hne | hHost
    · simp [hemp] at hne
    · cases p with
      | cloudEvents => simp [substitutedAddresses] at hu
      | mqttLocal | mqttRemote | zenoh | iceoryx =>
        have hok := hostNameOkFor_implies_hostNameOk _ name rfl hHost
        simp only [hostNameOk, Bool.and_eq_true, bne_iff_ne] at hok
        exact hok.1.2
  · exact hnw

/-- Given UUri host validity of `[v1.a+b]`, the host predicates and configuration checks
accept the literal for Zenoh and iceoryx2 and exclude it for both MQTT deployments
(`def~uri-text-grammar~1`, `dsn~up-transport-mqtt5-segment-authority-value~2`).
Direct and substituted message projections are exercised by separate guards below. -/
theorem ipvfuture_binding_isolation
    (hHost : host "[v1.a+b]" = true) :
    let lit := "[v1.a+b]"
    hostNameOk lit = true ∧ mqttHostOk lit = false ∧
      (configure { mapping := .zenoh, hostName := some lit }).isSome = true ∧
      (configure { mapping := .iceoryx, hostName := some lit }).isSome = true ∧
      (configure { mapping := .mqttLocal, hostName := some lit }).isNone = true ∧
      (configure { mapping := .mqttRemote, hostName := some lit }).isNone = true := by
  have hok : hostNameOk "[v1.a+b]" = true := by simp [hostNameOk, hHost]
  have hforb : "[v1.a+b]".toList.any mqttForbidden = true := by decide
  have hmqtt : mqttHostOk "[v1.a+b]" = false := by
    simp only [mqttHostOk, hok, hforb, Bool.not_true, Bool.and_false, Bool.false_and]
  simp [configure, Mapping.segmented, hostNameOkFor, hok, hmqtt, Option.guard, Option.isSome,
    Option.isNone, Option.any]

/-- The optional omitted-sink matching name never influences admission or emission: the gate
only reads the separate emission host. -/
theorem gate_ignores_local_name (c : Config) (x : Option String) (m : Message) :
    gate { c with localName := x } m = gate c m := by
  simp [gate, Config.emissionName, exceedsMqttPacketLimit, resolveAuthority]

/-- Setup refuses a segmented mapping without an emission host, but optional omitted-sink matching
stays optional. -/
theorem missing_host_refused :
    configure { mapping := .mqttLocal } = none ∧ configure { mapping := .zenoh } = none ∧
      configure { mapping := .iceoryx } = none ∧
      (configure { mapping := .mqttLocal, hostName := some "device1" }).isSome ∧
      configure { mapping := .cloudEvents } = some { mapping := .cloudEvents } := by
  decide

private theorem int32_range (x : Int32) : -2147483648 ≤ x.toInt ∧ x.toInt ≤ 2147483647 := by
  have h1 := Int32.minValue_le_toInt x
  have h2 := Int32.toInt_le x
  have e1 : Int32.minValue.toInt = -2147483648 := by decide
  have e2 : Int32.maxValue.toInt = 2147483647 := by decide
  omega

private theorem statusOf_toInt (x : Int32) : statusOf x.toInt = .ok x := by
  simp [statusOf, int32_range x, Int32.ofInt_toInt]

private theorem priorityOf_text (p : UPriority) : priorityOf (priorityText p) = .ok p := by
  cases p <;> rfl

private theorem kindOf_text (k : UMessageType) (ne : k ≠ .unspecified) :
    kindOf (typeText k) = some k := by
  cases k <;> first | rfl | exact absurd rfl ne

private theorem filter_prop {α : Type} (k key : String) (v : Option α) :
    (property k v).filter (·.1 == key) = if k = key then property k v else [] := by
  cases v <;> by_cases h : k = key <;> simp [property, h]

private theorem unique_of_filter {α : Type} (xs : List (String × α)) (k : String) (v : Option α)
    (h : xs.filter (·.1 == k) = property k v) : unique xs k = .ok v := by
  cases v <;> simp [unique, h, property]

private theorem valid_kind (m : Message) (ok : m.valid = true) : m.kind ≠ .unspecified := by
  intro h
  simp [Message.valid, Message.shape, h] at ok

private theorem ceUnsigned_ofNat (n : Nat) (lt : n < 2^31) : ceUnsigned (n : Int) = .ok n := by
  have h1 : ¬ ((n : Int) < 0) := by omega
  have h2 : ¬ ((n : Int) > 2147483647) := by omega
  simp only [ceUnsigned, cloudUInt, h1, h2, decide_false, Bool.or_false, Bool.false_eq_true,
    ↓reduceIte, Int.toNat_natCast]
  rw [UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)]

private theorem parseOpt_uri (P : TextParser) (x : Option Uri)
    (h : ∀ u, x = some u → P.uri u.render = some u) :
    parseOpt P.uri (x.map Uri.render) = .ok x := by
  cases x with
  | none => rfl
  | some u => simp [parseOpt, h u rfl]

private theorem parseOpt_id (P : TextParser) (x : Option Id)
    (h : ∀ r, x = some r → P.id (idText r) = some r) :
    parseOpt P.id (x.map idText) = .ok x := by
  cases x with
  | none => rfl
  | some r => simp [parseOpt, h r rfl]

private theorem mapM_unsigned (x : Option Nat) (lt : x.getD 0 < 2^31) :
    (x.map Int.ofNat).mapM ceUnsigned = .ok x := by
  cases x with
  | none => rfl
  | some n =>
    have := ceUnsigned_ofNat n (by simpa using lt)
    simp only [Option.map_some, Int.ofNat_eq_natCast, Option.mapM_some, this]
    rfl

private theorem mapM_status (x : Option Int32) : (x.map Int32.toInt).mapM statusOf = .ok x := by
  cases x with
  | none => rfl
  | some n => simp only [Option.map_some, Option.mapM_some, statusOf_toInt]; rfl

private theorem mapM_pformat (x : Option Nat) (le : x.getD 0 ≤ 65535) :
    (x.map Int.ofNat).mapM (fun n : Int =>
      if 0 ≤ n ∧ n ≤ 65535 then (.ok n.toNat : Except UCode Nat) else .error .invalidArgument) =
      .ok x := by
  cases x with
  | none => rfl
  | some n =>
    have h1 : (0 : Int) ≤ (n : Int) ∧ (n : Int) ≤ 65535 := by simp at le; omega
    simp only [Option.map_some, Int.ofNat_eq_natCast, Option.mapM_some, h1, and_self, ↓reduceIte,
      Int.toNat_natCast]
    rfl

/-- CloudEvent receive inverse (`dsn~cloudevents-uattributes-mapping-table~2`): under the trusted
text-parser contract, holding pointwise for the carried UUIDs and URIs, `uncloud` reconstructs
exactly the sent message, preserving absence versus present-empty strings, signed `commstatus`,
explicit zero integers and opaque binary data. -/
theorem cloud_round_trip (P : TextParser) (m : Message) (e : CloudEvent)
    (ok : cloud m = .ok e)
    (hId : P.id (idText m.id) = some m.id)
    (hSrc : P.uri m.source.render = some m.source)
    (hSink : ∀ u, m.sink = some u → P.uri u.render = some u)
    (hReq : ∀ r, m.requestId = some r → P.id (idText r) = some r) :
    uncloud P e = .ok m := by
  unfold cloud at ok
  split at ok; · cases ok
  rename_i hv
  split at ok; · cases ok
  rename_i himg
  have valid : m.valid = true := by simpa using hv
  have img : image .cloudEvents m = true := by simpa using himg
  simp only [image, Bool.and_eq_true, decide_eq_true_eq] at img
  have kind := valid_kind m valid
  injection ok with he
  have hs := congrArg CloudEvent.strings he
  have hn := congrArg CloudEvent.integers he
  have hd := congrArg CloudEvent.data he
  dsimp only at hs hn hd
  have str : ∀ (k : String) (v : Option String),
      (e.strings.filter (·.1 == k) = property k v) → unique e.strings k = .ok v :=
    fun k v h => unique_of_filter _ _ _ h
  have int : ∀ (k : String) (v : Option Int),
      (e.integers.filter (·.1 == k) = property k v) → unique e.integers k = .ok v :=
    fun k v h => unique_of_filter _ _ _ h
  have uSpec := str "specversion" (some "1.0") (by
    rw [← hs]
    first
      | (simp [List.filter_append, filter_prop]; done)
      | (simp [List.filter_append, filter_prop]; rfl))
  have uId := str "id" (some (idText m.id)) (by
    rw [← hs]
    first
      | (simp [List.filter_append, filter_prop]; done)
      | (simp [List.filter_append, filter_prop]; rfl))
  have uType := str "type" (some (typeText m.kind)) (by
    rw [← hs]
    first
      | (simp [List.filter_append, filter_prop]; done)
      | (simp [List.filter_append, filter_prop]; rfl))
  have uSrc := str "source" (some m.source.render) (by
    rw [← hs]
    first
      | (simp [List.filter_append, filter_prop]; done)
      | (simp [List.filter_append, filter_prop]; rfl))
  have uSink := str "sink" (m.sink.map Uri.render) (by
    rw [← hs]
    first
      | (simp [List.filter_append, filter_prop]; done)
      | (simp [List.filter_append, filter_prop]; rfl))
  have uPri := str "priority" (priorityText m.priority) (by
    rw [← hs]
    first
      | (simp [List.filter_append, filter_prop]; done)
      | (simp [List.filter_append, filter_prop]; rfl))
  have uTok := str "token" m.token (by
    rw [← hs]
    first
      | (simp [List.filter_append, filter_prop]; done)
      | (simp [List.filter_append, filter_prop]; rfl))
  have uReq := str "reqid" (m.requestId.map idText) (by
    rw [← hs]
    first
      | (simp [List.filter_append, filter_prop]; done)
      | (simp [List.filter_append, filter_prop]; rfl))
  have uTr := str "traceparent" m.trace (by
    rw [← hs]
    first
      | (simp [List.filter_append, filter_prop]; done)
      | (simp [List.filter_append, filter_prop]; rfl))
  have uCt := str "datacontenttype" (m.payload.map fun _ => "application/octet-stream") (by
    rw [← hs]
    first
      | (simp [List.filter_append, filter_prop]; done)
      | (simp [List.filter_append, filter_prop]; rfl))
  have uTtl := int "ttl" (m.ttl.map Int.ofNat) (by
    rw [← hn]
    first
      | (simp [List.filter_append, filter_prop]; done)
      | (simp [List.filter_append, filter_prop]; rfl))
  have uPl := int "plevel" (m.permission.map Int.ofNat) (by
    rw [← hn]
    first
      | (simp [List.filter_append, filter_prop]; done)
      | (simp [List.filter_append, filter_prop]; rfl))
  have uSt := int "commstatus" (m.status.map Int32.toInt) (by
    rw [← hn]
    first
      | (simp [List.filter_append, filter_prop]; done)
      | (simp [List.filter_append, filter_prop]; rfl))
  have uPf := int "pformat" (m.encoding.map Int.ofNat) (by
    rw [← hn]
    first
      | (simp [List.filter_append, filter_prop]; done)
      | (simp [List.filter_append, filter_prop]; rfl))
  have hWellTyped : ceAttrsWellTyped e = true := by
    have hStrLen : ∀ (k : String) (v : Option String),
        (e.strings.filter (·.1 == k) = property k v) →
        (e.strings.filter (·.1 == k)).length ≤ 1 := by
      intro k v h; rw [h]; cases v <;> simp [property]
    have hIntLen : ∀ (k : String) (v : Option Int),
        (e.integers.filter (·.1 == k) = property k v) →
        (e.integers.filter (·.1 == k)).length ≤ 1 := by
      intro k v h; rw [h]; cases v <;> simp [property]
    have hNoInt : ∀ k ∈ ceStringAttrs, (e.integers.filter (·.1 == k)).isEmpty = true := by
      intro k hk
      rw [← hn]
      simp only [ceStringAttrs, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [List.filter_append, filter_prop]
    have hNoStr : ∀ k ∈ ceIntAttrs, (e.strings.filter (·.1 == k)).isEmpty = true := by
      intro k hk
      rw [← hs]
      simp only [ceIntAttrs, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl <;>
        simp [List.filter_append, filter_prop]
    have hStrOk : ∀ k ∈ ceStringAttrs, (e.strings.filter (·.1 == k)).length ≤ 1 := by
      intro k hk
      simp only [ceStringAttrs, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hStrLen _ (some "1.0") (by rw [← hs]; simp [List.filter_append, filter_prop]; rfl)
      · exact hStrLen _ (some (idText m.id))
          (by rw [← hs]; simp [List.filter_append, filter_prop]; rfl)
      · exact hStrLen _ (some (typeText m.kind))
          (by rw [← hs]; simp [List.filter_append, filter_prop]; rfl)
      · exact hStrLen _ (some m.source.render)
          (by rw [← hs]; simp [List.filter_append, filter_prop]; rfl)
      · exact hStrLen _ (m.sink.map Uri.render)
          (by rw [← hs]; simp [List.filter_append, filter_prop])
      · exact hStrLen _ (priorityText m.priority)
          (by rw [← hs]; simp [List.filter_append, filter_prop])
      · exact hStrLen _ m.token (by rw [← hs]; simp [List.filter_append, filter_prop])
      · exact hStrLen _ (m.requestId.map idText)
          (by rw [← hs]; simp [List.filter_append, filter_prop])
      · exact hStrLen _ m.trace (by rw [← hs]; simp [List.filter_append, filter_prop])
      · exact hStrLen _ (m.payload.map fun _ => "application/octet-stream")
          (by rw [← hs]; simp [List.filter_append, filter_prop])
    have hIntOk : ∀ k ∈ ceIntAttrs, (e.integers.filter (·.1 == k)).length ≤ 1 := by
      intro k hk
      simp only [ceIntAttrs, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl
      · exact hIntLen _ (m.ttl.map Int.ofNat)
          (by rw [← hn]; simp [List.filter_append, filter_prop])
      · exact hIntLen _ (m.permission.map Int.ofNat)
          (by rw [← hn]; simp [List.filter_append, filter_prop])
      · exact hIntLen _ (m.status.map Int32.toInt)
          (by rw [← hn]; simp [List.filter_append, filter_prop])
      · exact hIntLen _ (m.encoding.map Int.ofNat)
          (by rw [← hn]; simp [List.filter_append, filter_prop])
    simp only [ceAttrsWellTyped, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    exact ⟨fun k hk => ⟨hNoInt k hk, hStrOk k hk⟩, fun k hk => ⟨hNoStr k hk, hIntOk k hk⟩⟩
  have body : m.encoding.isSome = m.payload.isSome ∧ m.encoding.getD 0 ≤ 65535 := by
    have hb : m.bodyValid = true := by
      simp only [Message.valid, Bool.and_eq_true] at valid; exact valid.2
    simp only [Message.bodyValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hb
    exact hb
  have pSink := parseOpt_uri P m.sink hSink
  have pReq := parseOpt_id P m.requestId hReq
  have mTtl := mapM_unsigned m.ttl img.1
  have mPl := mapM_unsigned m.permission img.2
  have mSt := mapM_status m.status
  have mPf := mapM_pformat m.encoding body.2
  have pId : parseOpt P.id (some (idText m.id)) = .ok (some m.id) := by simp [parseOpt, hId]
  have pSrc : parseOpt P.uri (some m.source.render) = .ok (some m.source) := by
    simp [parseOpt, hSrc]
  have kd := kindOf_text m.kind kind
  have pr := priorityOf_text m.priority
  have dataEnc : (e.data.isSome != m.encoding.isSome) = false := by
    rw [← hd, body.1]; simp
  simp only [uncloud, hWellTyped, uSpec, uId, uType, uSrc, uSink, uPri, uTok, uReq, uTr, uCt, uTtl,
    uPl, uSt, uPf, bind, Except.bind, pure, Except.pure, pId, pSrc, required, Option.bind_some, kd,
    pSink, pReq, pr, mTtl, mPl, mSt, mPf, dataEnc, bne_self_eq_false, Bool.false_eq_true,
    Bool.not_true, ↓reduceIte]
  rw [← hd]
  cases m
  simp_all

private theorem digitChar_isDigit (k : Nat) (hk : k < 10) : (Nat.digitChar k).isDigit = true := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => decide
  | n + 10 => omega

private theorem toDigitsCore_all_digit (fuel n : Nat) (ds : List Char)
    (hds : ds.all Char.isDigit = true) :
    (Nat.toDigitsCore 10 fuel n ds).all Char.isDigit = true := by
  induction fuel generalizing n ds with
  | zero => exact hds
  | succ f ih =>
    simp only [Nat.toDigitsCore]
    have hd : (Nat.digitChar (n % 10)).isDigit = true := digitChar_isDigit (n % 10) (by omega)
    split
    · simp [hd, hds]
    · exact ih (n / 10) (Nat.digitChar (n % 10) :: ds) (by simp [hd, hds])

private theorem toDigitsCore_ne_nil (fuel n : Nat) (ds : List Char) (hf : 0 < fuel) :
    Nat.toDigitsCore 10 fuel n ds ≠ [] := by
  induction fuel generalizing n ds with
  | zero => omega
  | succ f ih =>
    simp only [Nat.toDigitsCore]
    split
    · simp
    · cases f with
      | zero => simp [Nat.toDigitsCore]
      | succ f' => exact ih (n / 10) _ (by omega)

private theorem toDigits_props (n : Nat) :
    (Nat.toDigits 10 n) ≠ [] ∧ (Nat.toDigits 10 n).all Char.isDigit = true := by
  refine ⟨toDigitsCore_ne_nil (n + 1) n [] (by omega),
          toDigitsCore_all_digit (n + 1) n [] rfl⟩

private theorem unsignedDecimalText_toString (n : Nat) :
    unsignedDecimalText (toString n) = true := by
  have ⟨hne, hall⟩ := toDigits_props n
  have hrep : (toString n).toList = Nat.toDigits 10 n := by
    change (String.ofList (Nat.toDigits 10 n)).toList = Nat.toDigits 10 n
    simp
  have hneS : (toString n).isEmpty = false := by
    cases he : (toString n).isEmpty with
    | false => rfl
    | true =>
      have : (toString n) = "" := String.isEmpty_iff.mp he
      rw [this] at hrep
      exact absurd hrep.symm hne
  simp only [unsignedDecimalText, hneS, Bool.not_false, Bool.true_and, hrep, hall]

private theorem digit_ne_minus (c : Char) (hd : c.isDigit = true) : c ≠ '-' := by
  intro he; subst he; simp [Char.isDigit] at hd

private theorem signedDecimalText_toString (n : Int) :
    signedDecimalText (toString n) = true := by
  cases n with
  | ofNat k =>
    have ⟨hne, hall⟩ := toDigits_props k
    have hrep : (toString (Int.ofNat k)).toList = Nat.toDigits 10 k := by
      change (String.ofList (Nat.toDigits 10 k)).toList = Nat.toDigits 10 k
      simp
    unfold signedDecimalText
    rw [hrep]
    cases hd : Nat.toDigits 10 k with
    | nil => exact absurd hd hne
    | cons c cs =>
      rw [hd] at hall
      have hcd : c.isDigit = true := by
        simp only [List.all_cons, Bool.and_eq_true] at hall
        exact hall.1
      have hneMinus : c ≠ '-' := digit_ne_minus c hcd
      cases c with
      | mk val valid =>
        split
        · rename_i heq
          cases heq
          exact absurd rfl hneMinus
        · simp [hall]
  | negSucc k =>
    have ⟨hne, hall⟩ := toDigits_props (k + 1)
    have hrep : (toString (Int.negSucc k)).toList = '-' :: Nat.toDigits 10 (k + 1) := by
      change ("-" ++ String.ofList (Nat.toDigits 10 (k + 1))).toList = _
      simp
    unfold signedDecimalText
    rw [hrep]
    have hneB : (Nat.toDigits 10 (k + 1)).isEmpty = false := by
      cases h : Nat.toDigits 10 (k + 1) with
      | nil => exact absurd h hne
      | cons _ _ => rfl
    simp [hneB, hall]

private theorem decimal_of (P : TextParser) (n : Nat) (h : P.nat (toString n) = some n) :
    decimal P (toString n) = .ok n := by
  unfold decimal
  rw [unsignedDecimalText_toString n]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, h]

private theorem signed_of (P : TextParser) (n : Int) (h : P.int (toString n) = some n) :
    signed P (toString n) = .ok n := by
  unfold signed
  rw [signedDecimalText_toString n]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, h]

private theorem parseOpt_idBytes (P : TextParser) (x : Option Id)
    (h : ∀ r, x = some r → P.idBytes (idBytes r) = some r) :
    parseOpt P.idBytes (x.map idBytes) = .ok x := by
  cases x with
  | none => rfl
  | some r => simp [parseOpt, h r rfl]

private theorem mapM_decimal (P : TextParser) (x : Option Nat)
    (h : ∀ n, x = some n → P.nat (toString n) = some n) :
    (x.map toString).mapM (decimal P) = .ok x := by
  cases x with
  | none => rfl
  | some n => simp only [Option.map_some, Option.mapM_some, decimal_of P n (h n rfl)]; rfl

private theorem mapM_signed (P : TextParser) (x : Option Int32)
    (h : ∀ n, x = some n → P.int (toString n.toInt) = some n.toInt) :
    ((x.map fun n => toString n.toInt).mapM (signed P)) >>= (fun y => y.mapM statusOf) =
      (.ok x : Except UCode (Option Int32)) := by
  cases x with
  | none => rfl
  | some n =>
    simp only [Option.map_some, Option.mapM_some, signed_of P _ (h n rfl)]
    show (Except.ok (some n.toInt) : Except UCode (Option Int)) >>= (fun y => y.mapM statusOf) = _
    simp only [bind, Except.bind, Option.mapM_some, statusOf_toInt]
    rfl

/-- MQTT 5 whole-packet receive inverse (`dsn~up-transport-mqtt5-attributes-mapping~6`): under the
trusted text-parser contract, holding pointwise for the carried values, `unmqtt` reconstructs the
sent message from every mapped property exactly once, for any message whose TTL is canonical
(implicit TTL normalization maps a present zero to absence). -/
theorem mqtt_round_trip (P : TextParser) (name : String) (remote : Bool) (m : Message)
    (p : Packet) (ok : mqtt name remote m = .ok p) (canonical : m.ttl ≠ some 0)
    (hId : P.id (idText m.id) = some m.id)
    (hSrc : P.uri m.source.render = some m.source)
    (hSink : ∀ u, m.sink = some u → P.uri u.render = some u)
    (hReq : ∀ r, m.requestId = some r → P.idBytes (idBytes r) = some r)
    (hNat : ∀ n, (m.ttl = some n ∨ m.permission = some n ∨ m.encoding = some n) →
      P.nat (toString n) = some n)
    (hInt : ∀ x, m.status = some x → P.int (toString x.toInt) = some x.toInt) :
    unmqtt P p = .ok m := by
  unfold mqtt at ok
  split at ok; · cases ok
  rename_i hv
  split at ok; · cases ok
  have valid : m.valid = true := by simpa using hv
  have kind := valid_kind m valid
  injection ok with he
  have hp := congrArg Packet.properties he
  have hc := congrArg Packet.correlation he
  have hct := congrArg Packet.contentType he
  have hb := congrArg Packet.body he
  have hx := congrArg Packet.expiry he
  dsimp only at hp hc hct hb hx
  have str : ∀ (k : String) (v : Option String),
      (p.properties.filter (·.1 == k) = property k v) → unique p.properties k = .ok v :=
    fun k v h => unique_of_filter _ _ _ h
  have uP := str "uP" (some "1") (by
    rw [← hp]
    first
      | (simp [properties, List.filter_append, filter_prop]; done)
      | (simp [properties, List.filter_append, filter_prop]; rfl))
  have u1 := str "1" (some (idText m.id)) (by
    rw [← hp]
    first
      | (simp [properties, List.filter_append, filter_prop]; done)
      | (simp [properties, List.filter_append, filter_prop]; rfl))
  have u2 := str "2" (some (typeText m.kind)) (by
    rw [← hp]
    first
      | (simp [properties, List.filter_append, filter_prop]; done)
      | (simp [properties, List.filter_append, filter_prop]; rfl))
  have u3 := str "3" (some m.source.render) (by
    rw [← hp]
    first
      | (simp [properties, List.filter_append, filter_prop]; done)
      | (simp [properties, List.filter_append, filter_prop]; rfl))
  have u4 := str "4" (m.sink.map Uri.render) (by
    rw [← hp]
    first
      | (simp [properties, List.filter_append, filter_prop]; done)
      | (simp [properties, List.filter_append, filter_prop]; rfl))
  have u5 := str "5" (priorityText m.priority) (by
    rw [← hp]
    first
      | (simp [properties, List.filter_append, filter_prop]; done)
      | (simp [properties, List.filter_append, filter_prop]; rfl))
  have u6 := str "6" ((m.ttl.filter (· > 0)).map toString) (by
    rw [← hp]
    first
      | (simp [properties, List.filter_append, filter_prop]; done)
      | (simp [properties, List.filter_append, filter_prop]; rfl))
  have u7 := str "7" (m.permission.map toString) (by
    rw [← hp]
    first
      | (simp [properties, List.filter_append, filter_prop]; done)
      | (simp [properties, List.filter_append, filter_prop]; rfl))
  have u8 := str "8" (m.status.map fun n => toString n.toInt) (by
    rw [← hp]
    first
      | (simp [properties, List.filter_append, filter_prop]; done)
      | (simp [properties, List.filter_append, filter_prop]; rfl))
  have u10 := str "10" m.token (by
    rw [← hp]
    first
      | (simp [properties, List.filter_append, filter_prop]; done)
      | (simp [properties, List.filter_append, filter_prop]; rfl))
  have u11 := str "11" m.trace (by
    rw [← hp]
    first
      | (simp [properties, List.filter_append, filter_prop]; done)
      | (simp [properties, List.filter_append, filter_prop]; rfl))
  have body : m.encoding.isSome = m.payload.isSome ∧ m.encoding.getD 0 ≤ 65535 := by
    have hb' : m.bodyValid = true := by
      simp only [Message.valid, Bool.and_eq_true] at valid; exact valid.2
    simp only [Message.bodyValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hb'
    exact hb'
  have pId : parseOpt P.id (some (idText m.id)) = .ok (some m.id) := by simp [parseOpt, hId]
  have pSrc : parseOpt P.uri (some m.source.render) = .ok (some m.source) := by
    simp [parseOpt, hSrc]
  have pSink := parseOpt_uri P m.sink hSink
  have pReq : parseOpt P.idBytes p.correlation = .ok m.requestId := by
    rw [← hc]; exact parseOpt_idBytes P m.requestId hReq
  have kd := kindOf_text m.kind kind
  have pr := priorityOf_text m.priority
  have mPl := mapM_decimal P m.permission (fun n h => hNat n (Or.inr (Or.inl h)))
  have mSt := mapM_signed P m.status hInt
  have hTtlLt : m.ttl.getD 0 < 2^32 := by
    simp only [Message.valid, Bool.and_eq_true, decide_eq_true_eq] at valid
    exact valid.1.1.2
  have hPermLt : m.permission.getD 0 < 2^32 := by
    simp only [Message.valid, Bool.and_eq_true, decide_eq_true_eq] at valid
    exact valid.1.2
  have permBound : (m.permission.any (· ≥ 2^32)) = false := by
    cases hP : m.permission with
    | none => rfl
    | some k => simp [hP] at hPermLt ⊢; omega
  have hBodyRest : restoreBodyWith P.nat p.contentType p.body = some (m.encoding, m.payload) := by
    rw [← hct, ← hb]
    cases hE : m.encoding with
    | none =>
      have hPnone : m.payload = none := by
        cases hP : m.payload with
        | none => rfl
        | some _ => simp [hE, hP] at body
      simp [restoreBodyWith, Message.bytes, hPnone]
    | some e =>
      have heLe : e ≤ 65535 := by simpa [hE] using body.2
      have hNatE : P.nat (toString e) = some e := hNat e (Or.inr (Or.inr hE))
      cases hP : m.payload with
      | none => simp [hE, hP] at body
      | some bs =>
        simp only [restoreBodyWith, Option.map_some, Message.bytes, hP, Option.getD_some, guard,
          bind, Option.bind, pure, unsignedDecimalText_toString e, hNatE, heLe, ↓reduceIte]
  simp only [unmqtt, uP, u1, u2, u3, u4, u5, u6, u7, u8, u10, u11, bind, Except.bind, pure,
    Except.pure, pId, pSrc, required, Option.bind_some, kd, pSink, pReq, pr, mPl, permBound,
    hBodyRest, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  have sSt : (m.status.map fun n => toString n.toInt).mapM (signed P) =
      (.ok (m.status.map Int32.toInt) : Except UCode (Option Int)) := by
    cases hS : m.status with
    | none => rfl
    | some x =>
      simp only [Option.map_some, Option.mapM_some, signed_of P _ (hInt x hS)]
      rfl
  have st : (m.status.map Int32.toInt).mapM statusOf = (.ok m.status : Except UCode _) :=
    mapM_status m.status
  simp only [sSt, st]
  rw [← hx]
  have self : ∀ t : Option Nat, t = m.ttl →
      ({ id := m.id, kind := m.kind, source := m.source, sink := m.sink, priority := m.priority,
         ttl := t, permission := m.permission, status := m.status, requestId := m.requestId,
         token := m.token, trace := m.trace, encoding := m.encoding, payload := m.payload } :
         Message) = m := by
    intro t ht; subst ht; cases m; rfl
  cases hT : m.ttl with
  | none =>
    have e0 := self none hT.symm
    have hExp : mqttExpiry m = none := by simp [mqttExpiry, hT]
    have hRes : restoreTtl ((Option.filter (fun x => decide (x > 0)) none).map toString).toList
        (mqttExpiry m) = some 0 := by
      simp [hExp, restoreTtl]
    simp only [hRes, beq_self_eq_true, ↓reduceIte, e0, valid, Bool.not_true, Bool.false_eq_true]
  | some n =>
    have pos : 0 < n := by
      rcases Nat.eq_zero_or_pos n with z | z
      · exact absurd (by rw [hT, z]) canonical
      · exact z
    have hlt : n < 2^32 := by simpa [hT] using hTtlLt
    have nz : (n == 0) = false := by simp; omega
    have hRes : restoreTtl ((Option.filter (fun x => decide (x > 0)) (some n)).map toString).toList
        (mqttExpiry m) = some n := by
      simp [Option.filter, pos, restoreTtl, hlt, guard]
    have e1 := self (some n) hT.symm
    simp only [hRes, nz, Bool.false_eq_true, ↓reduceIte, e1, valid, Bool.not_true]


/-- Any concrete source authority containing an MQTT 5 topic-forbidden character (such as
`[v1.a+b]`) is rejected by `mqttLocalFilters` without broadening to `+`
(`dsn~up-transport-mqtt5-segment-authority-value~2`). -/
theorem mqttLocalFilters_rejects_forbidden_source (name : String) (p : Pattern)
    (neStar : p.source.authority ≠ "*") (neEmpty : p.source.authority.isEmpty = false)
    (forb : p.source.authority.toList.any mqttForbidden = true) :
    mqttLocalFilters name p = none := by
  have hAuth : mqttFilterAuthority name p.source.authority = none := by
    unfold mqttFilterAuthority
    simp [neStar, neEmpty, forb]
  unfold mqttLocalFilters mqttFilterUri
  cases hv : p.valid <;> cases huv : p.source.valid <;> simp [hAuth]

/-- Exact MQTT 5 Topic Filter projection checks across in-vehicle Publish, directed, all-wildcard
`(FFFF, FFFF)`, empty local-host substitution, off-vehicle D2D `+/{local.authority}`, and retained
local `Pattern.accepts` filtering (`dsn~up-transport-mqtt5-e2e-topic-filter-publish~2`,
`dsn~up-transport-mqtt5-e2e-topic-filter-directed~2`,
`dsn~up-transport-mqtt5-d2d-topic-filter~1`,
`dsn~up-transport-mqtt5-segment-authority-wildcard~1`,
`dsn~up-transport-mqtt5-segment-resource-wildcard~1`). See `#guard` checks below for `[v1.a+b]`
IPvFuture rejection. -/
theorem mqtt_filter_projection_checks :
    let both : Pattern := ⟨authorityOnly "*", some (authorityOnly "*")⟩
    let methodPat : Pattern := ⟨⟨"*", 65535, 65535, 255, 0⟩, some ⟨"device1", 0xAB, 1, 1, 0x12CD⟩⟩
    let localPubPat : Pattern := ⟨⟨"", 0x3BA, 1, 3, 0x9876⟩, none⟩
    let dirReq : Message :=
      { id := ⟨0x03E87000, 0x8000000000000021⟩, source := ⟨"vehicle1", 0x3BA, 1, 3, 0⟩
        sink := some ⟨"backend", 0xAB, 1, 1, 2⟩, kind := .request, priority := .cs4
        ttl := some 500 }
    let authPub : Message := { publication with sink := some (authorityOnly "remote") }
    let remoteSvc :=
      (register { config := { mapping := .mqttRemote, hostName := some "vehicle1" } }
        registration).2
    mqttLocalFilters "device1" both = some ["+/+/+/+/+", "+/+/+/+/+/+/+/+/+/+"] ∧
      mqttLocalFilters "device1" methodPat = some ["+/+/+/+/0/device1/AB/1/1/12CD"] ∧
      mqttLocalFilters "device1" localPubPat = some ["device1/3BA/1/3/9876"] ∧
      mqttRemoteFilter "vehicle1" = some "+/vehicle1" ∧
      mqttServiceFilters remoteSvc = some ["+/vehicle1"] ∧
      both.accepts none authPub = true ∧
      both.accepts none dirReq = true ∧
      both.accepts none publication = false := by
  decide +kernel

/-- When CONNACK reports `Session Present = 0`, `reconnect` clears broker-acknowledged state and
subscribes to every currently active Topic Filter with no unsubscribes
(`req~up-transport-mqtt5-resubscribe~2`). -/
theorem reconnect_session_absent (s : Session) :
    (reconnect s false).2 = { subscribe := s.active.eraseDups, unsubscribe := [] } ∧
      (reconnect s false).1.acknowledged = [] ∧
      (reconnect s false).1.connected = true := by
  refine ⟨?_, rfl, rfl⟩
  change diffFilters s.active [] = _
  simp [diffFilters, reconcileFilters]

/-- On resume, reconcile the known differences and reassert the desired membership of
every uncertain filter even if the last confirmed state agrees with current demand
(`req~up-transport-mqtt5-resubscribe~2`). -/
theorem reconnect_session_present_mem (s : Session) (f : String) :
    (f ∈ (reconnect s true).2.subscribe ↔
      f ∈ s.active ∧ (f ∉ s.acknowledged ∨ f ∈ s.uncertain)) ∧
    (f ∈ (reconnect s true).2.unsubscribe ↔
      (f ∈ s.acknowledged ∨ f ∈ s.uncertain) ∧ f ∉ s.active) := by
  have actions : (reconnect s true).2 = s.required := rfl
  simp [actions, Session.required, reconcileFilters, List.mem_eraseDups]

/-- If the broker agrees with the last confirmations outside the unresolved filters,
applying the resumed batch yields exactly the desired membership. Unresolved filters
can have either membership before the batch, including a request applied before ACK loss. -/
theorem reconnect_aligns_broker (s : Session) (broker : List String)
    (known : ∀ f ∉ s.uncertain, f ∈ broker ↔ f ∈ s.acknowledged) (f : String) :
    let a := (reconnect s true).2
    f ∈ ((broker ++ a.subscribe).filter fun x => !a.unsubscribe.contains x).eraseDups ↔
      f ∈ s.active := by
  obtain ⟨sub, unsub⟩ := reconnect_session_present_mem s f
  simp [List.mem_eraseDups, sub, unsub]
  by_cases hu : f ∈ s.uncertain
  · by_cases h : f ∈ s.active <;> simp [hu, h]
  · rw [known f hu]
    by_cases h : f ∈ s.acknowledged <;> simp [hu, h]

/-- No offline change can retire or create a ticket. ACKs cannot update disconnected state. -/
theorem offline_preserves_issued (s : Session) (filters : List String) (f : String) (id : Nat) :
    let result := s.disconnect.syncFilters filters
    result.2 = {} ∧ result.1.issuedSubscribe = s.issuedSubscribe ∧
      result.1.issuedUnsubscribe = s.issuedUnsubscribe ∧
      result.1.ackSubscribe f id = result.1 ∧ result.1.ackUnsubscribe f id = result.1 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A newly installed registration passes the binding's projection gate. -/
theorem register_checks_projection (s : Service) (k : Registration)
    (fresh : k ∉ s.listeners) (ok : (register s k).1 = .ok) :
    s.config.supportsPattern k.pattern = true := by
  cases h : s.config.supportsPattern k.pattern
  · simp [register, fresh, h] at ok
    repeat split at ok <;> try contradiction
  · rfl

private def mqttBase : Service :=
  { config := { mapping := .mqttLocal, hostName := some "device1" } }
private def mqttActive := (register mqttBase registration).2
private def mqttLive : Session := { cleanStart := false, sessionExpiry := 60, connected := true }
private def filterA := "device1/3BA/1/3/9876"
private def fire (s : Service) := (dispatch (arrive s (some publication) 1000) 1000).2

-- The caller that returned can win or lose. A third unmarked peer still blocks both.
private def returnedCallerOrigin : Bool := Id.run do
  let three := fire (fire (fire mqttActive))
  let (.waiting a, s) := startUnregister three registration (some 0) | return false
  let (.waiting b, t) := startUnregister s registration (some 1) | return false
  let u := returned t 0
  let v := returned u 2
  let winA := resumeUnregister v a
  let winB := resumeUnregister v b
  let newer := fire (register winB.2 registration).2
  return three.running.map (·.number) == [2,1,0] && a.caller == some 0 &&
    (resumeUnregister u a).1 == .waiting a && (resumeUnregister u b).1 == .waiting b &&
    v.running.map (·.number) == [1] && v.unregistering == [1] &&
    winA.1 == .done .ok && resumeUnregister winA.2 b == (.done .notFound, winA.2) &&
    winB.1 == .done .ok && resumeUnregister winB.2 a == (.done .notFound, winB.2) &&
    generation newer registration == some 1 && resumeUnregister newer a == (.done .notFound, newer)
#guard returnedCallerOrigin

-- Number 1 was not running at start. Later dispatch and marking cannot grant an exemption.
private def unmatchedCallerBarrier : Bool := Id.run do
  let (.waiting p, s) := startUnregister (fire mqttActive) registration (some 1) | return false
  let t := returned (fire s) 0
  let (.done .ok, gone) := startUnregister t registration (some 1) | return false
  let drained := returned gone 1
  return p.caller == none && s.running.map (·.number) == [0] && t.running.map (·.number) == [1] &&
    resumeUnregister t p == (.waiting p, t) && resumeUnregister gone p == (.waiting p, gone) &&
    resumeUnregister drained p == (.done .notFound, drained)
#guard unmatchedCallerBarrier

-- No exact source or directed-only sink encoding. Neither order can poison another listener.
private def mixedRegistrations : Bool := Id.run do
  let lit := "[v1.a+b]"
  let bad : Registration := ⟨⟨{ publication.source with authority := lit }, none⟩, 99⟩
  let directed : Registration := ⟨⟨⟨"*",1,1,1,0⟩, some ⟨lit,1,1,1,2⟩⟩, 98⟩
  let (.outOfRange, one) := register mqttBase bad | return false
  let (.ok, two) := register one registration | return false
  let some (off, actions) := mqttLive.disconnect.syncFromService two | return false
  return bad.pattern.valid && directed.pattern.valid && one == mqttBase && two == mqttActive &&
    register two bad == (.outOfRange, two) && register two directed == (.outOfRange, two) &&
    mqttServiceFilters two == some [filterA] && actions == {} &&
    (reconnect off true).2 == { subscribe := [filterA] } &&
    (register { mqttBase with config := { mapping := .zenoh } } bad).1 == .ok &&
    (register { mqttBase with config := { mapping := .mqttRemote } } registration).1 == .outOfRange
#guard mixedRegistrations

-- A Publish sink travels in property 4. Both delivery paths still test it locally.
private def publishOnlySink : Bool := Id.run do
  let plus := authorityOnly "[v1.a+b]"
  let msg := { publication with sink := some plus }
  let other := { publication with sink := some (authorityOnly "other") }
  let pat : Pattern := ⟨authorityOnly "*", some plus⟩
  let (.ok, ready) := register mqttBase ⟨pat,42⟩ | return false
  let some p := (mqtt "device1" false msg).toOption | return false
  let some (_, acts) := mqttLive.syncFromService ready | return false
  let q := arrive (arrive (arrive ready (some other) 1000) (some publication) 1000) (some msg) 1000
  return pat.valid && allPathWildcard plus && msg.valid && p.target == filterA &&
    p.properties.lookup "4" == some plus.render && mqttFilterUri "device1" plus == none &&
    mqttLocalFilters "device1" pat == some ["+/+/+/+/+"] &&
    mqttServiceFilters ready == some ["+/+/+/+/+"] && acts == { subscribe := ["+/+/+/+/+"] } &&
    q.owed.map (·.message) == [msg] && (scan pat none 1000 q.fifo).1 == some msg
#guard publishOnlySink

private def applyBatch (broker : List String) (a : SubscriptionActions) :=
  ((broker ++ a.subscribe).filter fun f => !a.unsubscribe.contains f).eraseDups

-- Apply requests at the broker but lose both types of reply before opposite offline edits.
private def lostAckReversals : Bool := Id.run do
  let some (sent, sub) := mqttLive.syncFromService mqttActive | return false
  let installed := applyBatch [] sub
  let (.done .ok, removed) := startUnregister mqttActive registration none | return false
  let some (off, _) := sent.disconnect.syncFromService removed | return false
  let (s, dropA) := reconnect off true
  let ack := sent.ackSubscribe filterA sent.lastIssue
  let some (dropping, unsub) := ack.syncFromService removed | return false
  let gone := applyBatch installed unsub
  let (.ok, added) := register removed registration | return false
  let some (off2, _) := dropping.disconnect.syncFromService added | return false
  let (t, addA) := reconnect off2 true
  let (reset, empty) := reconnect off false
  let (fresh, replay) := reconnect off2 false
  return installed == [filterA] && sent.pendingSubscribe == [filterA] &&
    off.pendingUnsubscribe == [filterA] && dropA == { unsubscribe := [filterA] } &&
    s.active == [] && applyBatch installed dropA == s.active && applyBatch [] dropA == [] &&
    (s.ackUnsubscribe filterA s.lastIssue).uncertain == [] &&
    unsub == { unsubscribe := [filterA] } && gone == [] && off2.pendingSubscribe == [filterA] &&
    t.active == [filterA] && addA == { subscribe := [filterA] } &&
    applyBatch gone addA == t.active &&
    applyBatch installed addA == t.active && (t.ackSubscribe filterA t.lastIssue).uncertain == [] &&
    empty == {} && reset.uncertain == [] && reset.acknowledged == [] &&
    replay == addA && fresh.issuedUnsubscribe == [] && fresh.acknowledged == [] &&
    fresh.ackSubscribe filterA sent.lastIssue == fresh &&
    (fresh.ackSubscribe filterA fresh.lastIssue).acknowledged == [filterA]
#guard lostAckReversals

-- No ACK credit for offline demand, a stale ticket, wrong direction, wrong filter or duplicate.
private def issuedAckOnly : Bool := Id.run do
  let some (off, act) := mqttLive.disconnect.syncFromService mqttActive | return false
  let (s, first) := reconnect off true
  let (t, replay) := reconnect s.disconnect true
  let settled := t.ackSubscribe filterA t.lastIssue
  let (u, dropA) := t.syncFilters []
  let (v, addA) := u.syncFilters [filterA]
  return act == {} && off.ackSubscribe filterA off.lastIssue == off && off.acknowledged == [] &&
    mqttLive.ackSubscribe filterA mqttLive.lastIssue == mqttLive &&
    first == { subscribe := [filterA] } && replay == first && t.lastIssue != s.lastIssue &&
    t.ackSubscribe filterA s.lastIssue == t && t.ackUnsubscribe filterA t.lastIssue == t &&
    t.ackSubscribe "other" t.lastIssue == t && settled.acknowledged == [filterA] &&
    settled.ackSubscribe filterA t.lastIssue == settled && settled.uncertain == [] &&
    dropA == { unsubscribe := [filterA] } && addA == first &&
    v.ackUnsubscribe filterA u.lastIssue == v && v.ackSubscribe filterA t.lastIssue == v &&
    (v.ackSubscribe filterA v.lastIssue).acknowledged == [filterA]
#guard issuedAckOnly

-- Two listeners share a still-unconfirmed filter. Removal of only one keeps it active.
#guard Id.run do
  let k := { registration with listener := 44 }
  let (.ok, both) := register mqttActive k | return false
  let some (sent, a) := mqttLive.syncFromService both | return false
  let (.done .ok, one) := startUnregister both registration none | return false
  let some (live, keep) := sent.syncFromService one | return false
  let some (off, _) := sent.disconnect.syncFromService one | return false
  return a == { subscribe := [filterA] } && keep == {} && live == sent &&
    (reconnect off true).2 == a && (reconnect off false).2 == a

/-- Sealed A-to-B reconnection trace driven from `Classic.Service.listeners` across both CONNACK
`Session Present` outcomes, plus shared-filter preservation and unacknowledged-subscription replay
(`req~up-transport-mqtt5-resubscribe~2`). -/
theorem reconnect_a_to_b_reconciliation :
    let cfg : Config := { mapping := .mqttLocal, hostName := some "device1" }
    let regA := registration
    let regA2 : Registration := { regA with listener := 8 }
    let regB : Registration := ⟨⟨{ publication.source with resource := 0x9877 }, none⟩, 7⟩
    let filterA := "device1/3BA/1/3/9876"
    let filterB := "device1/3BA/1/3/9877"
    let svcA := (register { config := cfg } regA).2
    let s0 : Session := { cleanStart := false, sessionExpiry := 60, connected := true }
    let s1 := ((s0.syncFromService svcA).map (·.1)).getD s0
    let sAck := s1.ackSubscribe filterA s1.lastIssue
    let svcB := (register (unregister svcA regA none).2 regB).2
    let sOff := ((sAck.disconnect.syncFromService svcB).map (·.1)).getD sAck
    let rec0 := reconnect sOff false
    let rec1 := reconnect sOff true
    let ticket := rec1.1.lastIssue
    let sConverged := (rec1.1.ackUnsubscribe filterA ticket).ackSubscribe filterB ticket
    -- Shared filter: two registrations share filterA; removing one keeps filterA active.
    let svcShared := (register svcA regA2).2
    let svcHalf := (unregister svcShared regA none).2
    let sShared := ((sAck.disconnect.syncFromService svcHalf).map (·.1)).getD sAck
    -- Unacknowledged filter before disconnect is still subscribed when Session Present = 1.
    let sUnack := s1.disconnect
    rec0.2 = { subscribe := [filterB], unsubscribe := [] } ∧
      rec1.2 = { subscribe := [filterB], unsubscribe := [filterA] } ∧
      sConverged.acknowledged = [filterB] ∧
      sConverged.pendingSubscribe = [] ∧ sConverged.pendingUnsubscribe = [] ∧
      (reconnect sShared true).2 = { subscribe := [], unsubscribe := [] } ∧
      (reconnect sShared false).2 = { subscribe := [filterA], unsubscribe := [] } ∧
      (reconnect sUnack true).2 = { subscribe := [filterA], unsubscribe := [] } := by
  decide +kernel

/-- A concrete text parser used to show the trusted contract is satisfiable on fixtures: URIs via
`hintUri`, hyphenated UUID text and network-order Correlation Data via hexadecimal/byte folding,
and decimals via the core string parsers. -/
def fixtureParser : TextParser where
  uri s := hintUri s.toUTF8.toList
  id s := do
    let n ← parseHex 32 (String.ofList (s.toList.filter (· != '-')))
    return ⟨UInt64.ofNat (n / 2^64), UInt64.ofNat (n % 2^64)⟩
  idBytes bs := do
    guard (bs.length == 16)
    let n := bs.foldl (fun acc b => acc * 256 + b.toNat) 0
    return ⟨UInt64.ofNat (n / 2^64), UInt64.ofNat (n % 2^64)⟩
  nat s := s.toNat?
  int s := s.toInt?


/-! ## Resolved authority checks; draining unregistration -/

/-- A barred new pattern is refused after validity, duplicate and capacity checks. -/
theorem registerChecked_denied (s : Service) (k : Registration)
    (free : retiring s k = false) (hp : s.config.push = true)
    (hv : k.pattern.valid = true) (hd : patternDenied s.config k.pattern = true)
    (hn : s.listeners.contains k = false)
    (hc : s.listeners.length < s.config.limit ∧
      (s.listeners.filter (·.pattern == k.pattern)).length < s.config.perPattern) :
    registerChecked s k = (.permissionDenied, s) := by
  have hn' : k ∉ s.listeners := by simpa using hn
  have hc' : ¬(s.listeners.length ≥ s.config.limit ||
      (s.listeners.filter (·.pattern == k.pattern)).length ≥ s.config.perPattern) := by
    simp [Nat.not_le.mpr hc.1, Nat.not_le.mpr hc.2]
  simp [registerChecked, free, register, hp, hv, hd, hn', hc']

/-- A wildcard source is barred when the configured denied list is nonempty and the
new-registration capacity checks pass. -/
theorem registerChecked_wildcard (s : Service) (k : Registration)
    (free : retiring s k = false) (hp : s.config.push = true)
    (hv : k.pattern.valid = true) (hw : k.pattern.source.authority = "*")
    (hne : s.config.denied ≠ []) (hn : s.listeners.contains k = false)
    (hc : s.listeners.length < s.config.limit ∧
      (s.listeners.filter (·.pattern == k.pattern)).length < s.config.perPattern) :
    registerChecked s k = (.permissionDenied, s) := by
  apply registerChecked_denied s k free hp hv _ hn hc
  cases h : s.config.denied with
  | nil => exact absurd h hne
  | cons x xs => simp [patternDenied, authorityDenied, hw, h]

/-- A tuple outside retirement uses the compatibility registration order. -/
theorem registerChecked_allowed (s : Service) (k : Registration)
    (free : retiring s k = false) : registerChecked s k = register s k := by
  simp [registerChecked, free]

/-- A committed invocation for a message from or to a denied authority never starts; it is
discharged from the queue (`req~utransport-registerlistener-prevent-unauthorized-access~2`). -/
theorem dispatch_denied (s : Service) (now : Nat) (call : Invocation) (xs : List Invocation)
    (ho : s.owed = call :: xs) (hd : messageDenied s.config call.message = true) :
    dispatch s now = (none, { s with owed := xs }) := by
  simp [dispatch, ho, hd]

/-- A checked arrival never changes the registrations. -/
theorem arriveChecked_listeners (s : Service) (pdu : Option Message) (now : Nat) :
    (arriveChecked s pdu now).listeners = s.listeners := rfl

/-- A message from or to a denied authority commits no invocation. -/
theorem arriveChecked_denied (s : Service) (m : Message) (now : Nat)
    (hd : messageDenied s.config m = true) : (arriveChecked s (some m) now).owed = s.owed := by
  simp [arriveChecked, arrive, hd]

/-- Every invocation a checked arrival adds belongs to a registration whose current generation
is not draining. -/
theorem arriveChecked_commits_shown (s : Service) (pdu : Option Message) (now : Nat) :
    ∀ i ∈ (arriveChecked s pdu now).owed, i ∈ s.owed ∨
      (i.key ∈ s.listeners ∧ s.drainingKey i.key = false) := by
  intro i hi
  simp only [arriveChecked, arrive, List.mem_append] at hi
  rcases hi with hi | hi
  · exact Or.inl hi
  · right
    rw [List.mem_filterMap] at hi
    obtain ⟨⟨k, n⟩, hk, he⟩ := hi
    have hmem := List.fst_mem_of_mem_zipIdx hk
    cases pdu with
    | none => simp at he
    | some m =>
      simp only [Option.map_some, Option.some.injEq] at he
      subst he
      simp only [List.mem_filter] at hmem
      obtain ⟨hshown, _⟩ := hmem
      simpa using hshown

/-- All other decisions keep their priority, including repeat and capacity. -/
theorem register_priority_agrees (s : Service) (k : Registration) :
    registerChecked s k =
      if retiring s k then (.failedPrecondition, s) else register s k := rfl

theorem registration_fenced (s : Service) (k : Registration) (wait : retiring s k) :
    registerChecked s k = (.failedPrecondition, s) := by simp [registerChecked, wait]

theorem invalid_pull_inert (s : Service) (p : Pattern) (now : Nat)
    (pull : s.config.pull) (bad : p.valid = false) :
    receive s p now = (.error .invalidArgument, s) := by simp [receive, pull, bad]

/-- The compatibility result keeps the generation and origin of each concurrent wait. -/
theorem unregister_wait_retained (s t : Service) (k : Registration) (caller : Option Nat)
    (p : PendingUnregister) (wait : startUnregister s k caller = (.waiting p, t)) :
    (unregister s k caller).2.pendingUnregister = p :: t.pendingUnregister := by
  simp [unregister, wait]

/-- A wait cannot be resumed through the wrapper without its saved identity. -/
theorem resumePending_unknown (s : Service) (p : PendingUnregister)
    (absent : p ∉ s.pendingUnregister) : resumePending s p = (some .notFound, s) := by
  simp [resumePending, absent]

private theorem scan_source (p : Pattern) (name : Option String) (now : Nat)
    (xs : List (Option Message)) (m : Message) (hit : (scan p name now xs).1 = some m) :
    some m ∈ xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    cases x with
    | none => exact .tail _ (ih hit)
    | some v =>
      simp only [scan] at hit
      split at hit
      · exact .tail _ (ih hit)
      · split at hit
        · cases hit
          exact .head _
        · exact .tail _ (ih hit)

/-- Every delivered message was present in the incoming queue and passed the current ACL. -/
theorem receive_authorized (s : Service) (p : Pattern) (now : Nat) (m : Message)
    (ok : (receive s p now).1 = .ok m) :
    some m ∈ s.fifo ∧ messageDenied s.config m = false := by
  let clean := s.fifo.filter fun pdu => !pdu.any (messageDenied s.config)
  have hit : (scan p s.config.localName now clean).1 = some m := by
    unfold receive at ok
    repeat' first | contradiction | split at ok
    · change ((scan p s.config.localName now clean).1.elim
        (.error .notFound) Except.ok : Except UCode Message) = .ok m at ok
      cases h : (scan p s.config.localName now clean).1 <;> simp [h] at ok
      subst m
      rfl
  simpa [clean] using scan_source p s.config.localName now clean m hit

/-- A denied arrival cannot spend queue capacity or callback identities on either entry. -/
theorem denied_arrival_inert (s : Service) (m : Message) (now : Nat)
    (denied : messageDenied s.config m) :
    arrive s (some m) now = s ∧ arriveChecked s (some m) now = s := by
  have empty (xs : List Registration) : xs.filter (fun _ => false) = [] := by
    induction xs <;> simp_all
  simp [arriveChecked, arrive, denied, empty]

/-- Old denied entries are invisible and cannot hide the earliest allowed match. -/
theorem denied_head_skipped (s : Service) (p : Pattern) (now : Nat) (m : Message)
    (pull : s.config.pull) (valid : p.valid) (allowed : patternDenied s.config p = false)
    (supported : s.config.supportsPattern p) (denied : messageDenied s.config m) :
    receive { s with fifo := some m :: s.fifo } p now = receive s p now := by
  simp [receive, pull, valid, allowed, supported, denied]

namespace HammerFixA1

private def secretCfg : Config :=
  { mapping := .cloudEvents, push := true, pull := true, limit := 4, perPattern := 4
    localName := some "ecusecret", hostName := some "ecusecret", denied := ["ecusecret"]
    senders := some ["ecusecret"] }
private def secretSvc : Service := { config := secretCfg }
private def directReg : Registration := ⟨⟨⟨"ecusecret", 1, 1, 1, 0x8000⟩, none⟩, 1⟩
private def wildcardReg : Registration := ⟨⟨⟨"*", 1, 1, 1, 0x8000⟩, none⟩, 1⟩
private def emptyLocalReg : Registration := ⟨⟨⟨"", 1, 1, 1, 0x8000⟩, none⟩, 2⟩
private def secretMsg : Message :=
  { id := ⟨0x0190000000007001, 0x8000000000000001⟩, kind := .publish
    source := ⟨"ecusecret", 1, 1, 1, 0x8000⟩, sink := none, ttl := none }
private def emptyLocalMsg : Message := { secretMsg with source := ⟨"", 1, 1, 1, 0x8000⟩ }

/-- An existing wildcard listener, installed directly (the wildcard is no longer registrable on
this configuration), together with its generation. -/
private def seededWildcard : Service :=
  { secretSvc with listeners := [wildcardReg], generations := [(wildcardReg, 0)]
                   nextGeneration := 1 }
private def otherMsg : Message := { secretMsg with source := ⟨"ecuother", 1, 1, 1, 0x8000⟩ }

/-- Regression on the fixture: the wildcard and empty-local registrations are
refused like the direct one, capacity precedes denial, the gate resolves the empty local
authority, and an existing wildcard listener (seeded directly, since `register` now refuses the
wildcard) never starts the denied callback, while the same listener does start one for an
allowed authority. -/
theorem h2_02_authority_regression :
    (registerChecked secretSvc directReg).1 = .permissionDenied ∧
    (registerChecked secretSvc wildcardReg).1 = .permissionDenied ∧
    (registerChecked secretSvc emptyLocalReg).1 = .permissionDenied ∧
    (registerChecked { config := { secretCfg with limit := 0 } } directReg).1 =
      .resourceExhausted ∧
    gate secretCfg emptyLocalMsg = none ∧
    seededWildcard.listeners = [wildcardReg] ∧
    (arriveChecked seededWildcard (some secretMsg) 10).owed = [] ∧
    (dispatch (arrive seededWildcard (some secretMsg) 10) 10).1 = none ∧
    (arriveChecked seededWildcard (some otherMsg) 10).owed.length = 1 ∧
    (dispatch (arrive seededWildcard (some otherMsg) 10) 10).1.isSome = true := by
  decide

/-- A fresh registration (not already listed) whose resolved authority is denied is
never newly listed by `register`. A repeat of an already listed registration is outside this
statement: `register` checks repeats before denial and leaves an existing listing as it is. -/
theorem register_denied_not_listed (s : Service) (k : Registration)
    (fresh : s.listeners.contains k = false) (denied : patternDenied s.config k.pattern = true) :
    k ∉ (register s k).2.listeners := by
  have notMem : k ∉ s.listeners := by simpa using fresh
  unfold register
  dsimp only
  repeat (first | exact notMem | split)
  all_goals simp_all

/-- A barred arrival is inert. An unauthorized pull preserves the entire FIFO. -/
theorem denied_fifo_regression :
    arriveChecked secretSvc (some secretMsg) 10 = secretSvc ∧
    arrive secretSvc (some emptyLocalMsg) 10 = secretSvc ∧
    receive { secretSvc with fifo := [some secretMsg] } directReg.pattern 10 =
      (.error .permissionDenied, { secretSvc with fifo := [some secretMsg] }) := by
  exact ⟨rfl, rfl, rfl⟩

#guard let busy := (dispatch queued 1000).2
       let wait := unregister busy registration none
       let drain := startUnregisterDraining busy registration none
       (registerChecked wait.2 registration).1 == .failedPrecondition &&
         (registerChecked drain.2 registration).1 == .failedPrecondition &&
         (resumePending (returned wait.2 0) ⟨registration, 0, none⟩).1 == some .ok

/-- An outside call can resume the saved generation after its callback returns. -/
theorem unregister_resume_regression :
    let busy := (dispatch queued 1000).2
    let wait := unregister busy registration none
    let token : PendingUnregister := ⟨registration, 0, none⟩
    let done := resumePending (returned wait.2 0) token
    wait.1 = none ∧ wait.2.pendingUnregister = [token] ∧
      done.1 = some .ok ∧ done.2.pendingUnregister = [] ∧ done.2.listeners = [] := by decide

private def pushCfg : Config := { mapping := .cloudEvents, localName := some "local", limit := 2 }
private def msg (n : Nat) : Message :=
  { id := ⟨UInt64.ofNat (1000 * 65536 + 0x7000 + n), 0x8000000000000001⟩
    source := ⟨"device1", 0x3BA, 1, 3, 0x9876⟩, kind := .publish, priority := .cs1, ttl := some 50 }
private def reg : Registration := ⟨⟨(msg 0).source, none⟩, 42⟩

/-- Classic regression on the fixture: after a draining start, the new arrival
commits nothing to the ending generation, no fresh callback starts, and once the in-flight
callback returns the unregistration completes and clears its mark. -/
theorem h3_04_classic_drain_regression :
    (let s0 := (register { config := pushCfg } reg).2
     let s1 := arriveChecked s0 (some (msg 0)) 1000
     let (inv0, s2) := dispatch s1 1000
     let (uRes, s3) := startUnregisterDraining s2 reg none
     let s4 := arriveChecked s3 (some (msg 1)) 1001
     let (inv1, s5) := dispatch s4 1001
     let s6 := returned s5 0
     match inv0, uRes, inv1 with
     | some i0, .waiting p, none =>
       i0.number == 0 && p.generation == 0 && s4.owed.isEmpty &&
       (resumeUnregisterDraining s6 p).1 == .done .ok &&
       (resumeUnregisterDraining s6 p).2.draining.isEmpty
     | _, _, _ => false) = true := by
  decide

/-- Overlap regression on the fixture. Outside callers A and B
both start draining generation 0 while callback 0 runs. After the return, A completes and the
registration comes back as generation 1, whose callback 1 runs while outside caller Q drains it.
B's stale generation-0 token then completes with `NotFound` and keeps Q's live mark
`(reg, 1)`, so the next checked arrival commits nothing; without that mark it would commit one
invocation. Once callback 1 returns, Q completes and clears its own mark. -/
theorem s1_1_classic_stale_token_regression :
    (let s0 := (register { config := pushCfg } reg).2
     let s1 := arriveChecked s0 (some (msg 0)) 1000
     let (inv0, s2) := dispatch s1 1000
     let (uA, s3) := startUnregisterDraining s2 reg none
     let (uB, s4) := startUnregisterDraining s3 reg none
     let s5 := returned s4 0
     match inv0, uA, uB with
     | some _, .waiting pA, .waiting pB =>
       let (rA, s6) := resumeUnregisterDraining s5 pA
       let (c1, s7) := register s6 reg
       let s8 := arriveChecked s7 (some (msg 1)) 1000
       let (inv1, s9) := dispatch s8 1000
       match inv1, startUnregisterDraining s9 reg none with
       | some i1, (.waiting pQ, s10) =>
         let (rB, s11) := resumeUnregisterDraining s10 pB
         let s12 := arriveChecked s11 (some (msg 2)) 1000
         let (rQ, s13) := resumeUnregisterDraining (returned s12 1) pQ
         rA == .done .ok && c1 == .ok && pA.generation == 0 && pB.generation == 0 &&
         i1.generation == 1 && pQ.generation == 1 && s10.draining == [(reg, 1)] &&
         rB == .done .notFound && s11.draining == [(reg, 1)] && s11.drainingKey reg &&
         s11.owed.isEmpty && s12.owed.isEmpty && (dispatch s12 1000).1.isNone &&
         (arriveChecked { s11 with draining := [] } (some (msg 2)) 1000).owed.length == 1 &&
         rQ == .done .ok && s13.draining.isEmpty
       | _, _ => false
     | _, _, _ => false) = true := by
  decide

end HammerFixA1

/-! ## Draining unregistration (`startUnregisterDraining`, `resumeUnregisterDraining`) -/

/-- The draining start reports exactly the held `startUnregister` result. -/
theorem startUnregisterDraining_fst (s : Service) (k : Registration) (caller : Option Nat) :
    (startUnregisterDraining s k caller).1 = (startUnregister s k caller).1 := by
  rcases h : startUnregister s k caller with ⟨code | p, t⟩ <;>
    simp [startUnregisterDraining, h]

/-- A waiting start marks exactly the captured generation as draining, replacing any older mark
for the same registration. -/
theorem startUnregisterDraining_waiting (s : Service) (k : Registration) (caller : Option Nat)
    (p : PendingUnregister) (t : Service) (h : startUnregister s k caller = (.waiting p, t)) :
    startUnregisterDraining s k caller =
      (.waiting p, { t with draining :=
        (p.key, p.generation) :: t.draining.filter (·.1 != p.key) }) := by
  simp [startUnregisterDraining, h]

/-- A completed start leaves no draining mark for the registration. -/
theorem startUnregisterDraining_done (s : Service) (k : Registration) (caller : Option Nat)
    (code : UCode) (t : Service) (h : startUnregister s k caller = (.done code, t)) :
    startUnregisterDraining s k caller =
      (.done code, { t with draining := t.draining.filter (·.1 != k) }) := by
  simp [startUnregisterDraining, h]

/-- The draining start changes only the draining marks of the held start's service. -/
theorem startUnregisterDraining_snd (s : Service) (k : Registration) (caller : Option Nat) :
    { (startUnregisterDraining s k caller).2 with draining := [] } =
      { (startUnregister s k caller).2 with draining := [] } := by
  rcases h : startUnregister s k caller with ⟨code | p, t⟩ <;>
    simp [startUnregisterDraining, h]

/-- The draining resume reports exactly the held `resumeUnregister` result. -/
theorem resumeUnregisterDraining_fst (s : Service) (p : PendingUnregister) :
    (resumeUnregisterDraining s p).1 = (resumeUnregister s p).1 := by
  rcases h : resumeUnregister s p with ⟨code | q, t⟩ <;>
    simp [resumeUnregisterDraining, h]

/-- A resume that still waits keeps the held service, draining mark included. -/
theorem resumeUnregisterDraining_waiting (s : Service) (p q : PendingUnregister) (t : Service)
    (h : resumeUnregister s p = (.waiting q, t)) :
    resumeUnregisterDraining s p = (.waiting q, t) := by
  simp [resumeUnregisterDraining, h]

/-- A completed resume clears exactly the token's own draining mark `(p.key, p.generation)`. -/
theorem resumeUnregisterDraining_done (s : Service) (p : PendingUnregister) (code : UCode)
    (t : Service) (h : resumeUnregister s p = (.done code, t)) :
    resumeUnregisterDraining s p =
      (.done code, { t with draining := t.draining.filter (· != (p.key, p.generation)) }) := by
  simp [resumeUnregisterDraining, h]

/-- A completed resume keeps every draining mark other than the token's own exact pair. -/
theorem resumeUnregisterDraining_done_keeps_other (s : Service) (p : PendingUnregister)
    (code : UCode) (t : Service) (h : resumeUnregister s p = (.done code, t))
    (m : Registration × Nat) (hm : m ∈ t.draining) (hne : m ≠ (p.key, p.generation)) :
    m ∈ (resumeUnregisterDraining s p).2.draining := by
  rw [resumeUnregisterDraining_done s p code t h]
  simp [List.mem_filter, hm, hne]

/-- A token whose generation is not the registration's current one leaves the held service
unchanged: it waits on its own generation's running callbacks or completes with `NotFound`. -/
theorem resumeUnregister_stale (s : Service) (p : PendingUnregister)
    (hg : generation s p.key ≠ some p.generation) :
    resumeUnregister s p = (if p.blocked s then .waiting p else .done .notFound, s) := by
  have hact : (s.listeners.contains p.key && generation s p.key == some p.generation) = false := by
    simp [hg]
  unfold resumeUnregister
  simp only [hact, Bool.false_eq_true, ↓reduceIte]
  split <;> rfl

/-- Draining-mark removal of the pair `x` preserves `Service.drainingKey` whenever `x` is not the
service's current generation of its registration. -/
theorem drainingKey_filter_stale (s : Service) (x : Registration × Nat)
    (hx : generation s x.1 ≠ some x.2) (k : Registration) :
    { s with draining := s.draining.filter (· != x) }.drainingKey k = s.drainingKey k := by
  unfold Service.drainingKey
  simp only [generation] at hx ⊢
  induction s.draining with
  | nil => rfl
  | cons y ys ih =>
    by_cases hy : y = x
    · subst hy
      have hf : (y.1 == k && s.generations.lookup k == some y.2) = false := by
        by_cases hk : y.1 = k
        · subst hk; simp [hx]
        · simp [hk]
      simp [List.any_cons, hf, ih]
    · simp [List.any_cons, hy, ih]

/-- (stale completion): a token for a generation that is no longer current completes with
`NotFound` once unblocked and changes nothing but its own, already dead, draining mark. -/
theorem resumeUnregisterDraining_stale_notFound (s : Service) (p : PendingUnregister)
    (hg : generation s p.key ≠ some p.generation) (hb : p.blocked s = false) :
    resumeUnregisterDraining s p =
      (.done .notFound, { s with draining := s.draining.filter (· != (p.key, p.generation)) }) :=
  resumeUnregisterDraining_done s p .notFound s (by simp [resumeUnregister_stale s p hg, hb])

/-- (stale completion): whatever a stale token's resume returns, every registration keeps
its draining status, so a replacement generation that is draining stays hidden. -/
theorem resumeUnregisterDraining_stale_drainingKey (s : Service) (p : PendingUnregister)
    (hg : generation s p.key ≠ some p.generation) (k : Registration) :
    (resumeUnregisterDraining s p).2.drainingKey k = s.drainingKey k := by
  cases hb : p.blocked s
  · rw [resumeUnregisterDraining_stale_notFound s p hg hb]
    exact drainingKey_filter_stale s (p.key, p.generation) hg k
  · rw [resumeUnregisterDraining_waiting s p p s (by simp [resumeUnregister_stale s p hg, hb])]

/-- (stale completion): the live mark `(p.key, g')` of a replacement generation `g'`
survives a stale token's resume. -/
theorem resumeUnregisterDraining_stale_keeps_replacement (s : Service) (p : PendingUnregister)
    (hg : generation s p.key ≠ some p.generation) (g' : Nat) (hne : g' ≠ p.generation)
    (hm : (p.key, g') ∈ s.draining) :
    (p.key, g') ∈ (resumeUnregisterDraining s p).2.draining := by
  cases hb : p.blocked s
  · rw [resumeUnregisterDraining_stale_notFound s p hg hb]
    simp [List.mem_filter, hm, hne]
  · rw [resumeUnregisterDraining_waiting s p p s (by simp [resumeUnregister_stale s p hg, hb])]
    exact hm

/-- (stale completion): while registration `k`'s current generation drains, a stale
token's resume leaves the queue as it was and the next checked arrival commits nothing to `k`. -/
theorem resumeUnregisterDraining_stale_blocks_arrival (s : Service) (p : PendingUnregister)
    (hg : generation s p.key ≠ some p.generation) (k : Registration)
    (hk : s.drainingKey k = true) (pdu : Option Message) (now : Nat) :
    (resumeUnregisterDraining s p).2.owed = s.owed ∧
      ∀ i ∈ (arriveChecked (resumeUnregisterDraining s p).2 pdu now).owed,
        i ∈ s.owed ∨ i.key ≠ k := by
  have howed : (resumeUnregisterDraining s p).2.owed = s.owed := by
    cases hb : p.blocked s
    · rw [resumeUnregisterDraining_stale_notFound s p hg hb]
    · rw [resumeUnregisterDraining_waiting s p p s (by simp [resumeUnregister_stale s p hg, hb])]
  refine ⟨howed, fun i hi => ?_⟩
  rcases arriveChecked_commits_shown _ pdu now i hi with hold | ⟨_, hfree⟩
  · exact Or.inl (howed ▸ hold)
  · right
    intro hik
    rw [hik, resumeUnregisterDraining_stale_drainingKey s p hg k, hk] at hfree
    exact Bool.noConfusion hfree

/-- The draining resume changes only the draining marks of the held resume's service. -/
theorem resumeUnregisterDraining_snd (s : Service) (p : PendingUnregister) :
    { (resumeUnregisterDraining s p).2 with draining := [] } =
      { (resumeUnregister s p).2 with draining := [] } := by
  rcases h : resumeUnregister s p with ⟨code | q, t⟩ <;>
    simp [resumeUnregisterDraining, h]

end Classic

/-- Fixture: a policy-admitted `RpcRequest` from the MQTT 5 walkthrough
(`up://vehicle1/3BA/1/3/0` to `up://backend/AB/1/1/2`) carrying a given `token`. -/
def tokenRequest (token : String) : Message :=
  { id := ⟨0x03E87000, 0x8000000000000021⟩, source := ⟨"vehicle1", 0x3BA, 1, 3, 0⟩
    sink := some ⟨"backend", 0xAB, 1, 1, 2⟩, kind := .request, priority := .cs4
    ttl := some 500, token := some token }

/-- Fixture: off-vehicle MQTT configuration with a checked emission host. -/
def remoteConfig : Classic.Config := { mapping := .mqttRemote, hostName := some "vehicle1" }

-- Fixed MQTT 5 string ceiling: 65,535 encoded bytes pass, 65,536 lie outside the domain.
#guard (tokenRequest ("".pushn 'a' 65535)).valid
#guard Classic.gate remoteConfig (tokenRequest ("".pushn 'a' 65535)) = none
#guard Classic.gate remoteConfig (tokenRequest ("".pushn 'a' 65536)) = some .domain
#guard (Classic.mqtt "vehicle1" true (tokenRequest ("".pushn 'a' 65536))).toOption.isNone
-- Multibyte text is measured in encoded bytes: 21,845 three-byte characters (65,535 bytes) pass,
-- 21,846 (65,538 bytes) are refused.
#guard Classic.gate remoteConfig (tokenRequest ("".pushn '€' 21845)) = none
#guard Classic.gate remoteConfig (tokenRequest ("".pushn '€' 21846)) = some .domain
-- `U+0000` is excluded from MQTT 5 UTF-8 strings.
#guard Classic.gate remoteConfig (tokenRequest "ab\x00cd") = some .domain
-- Absent and present-empty strings stay in-domain and distinct.
#guard Classic.gate remoteConfig (tokenRequest "") = none
#guard (Classic.mqtt "vehicle1" true (tokenRequest "")).toOption.bind
  (·.properties.lookup "10") = some ""
-- Earlier validation keeps precedence over the wire-limit domain check.
#guard Classic.gate remoteConfig
  { tokenRequest ("".pushn 'a' 65536) with ttl := none } = some .validation
-- A smaller negotiated payload-only limit (`maxBytes`) stays in-domain and fails at step 4.
#guard Classic.gate { remoteConfig with maxBytes := 0 }
  { tokenRequest "" with payload := some [1], encoding := some 0 } = some .negotiated
-- Broker-negotiated MQTT 5 Maximum Packet Size (`maxPacketBytes`) applies to the complete
-- QoS 0 packet `1 + varIntSize(RL) + RL` at step 4, independent of payload `maxBytes`, while
-- fixed wire limits remain intrinsic at step 3 (`mqtt_5.adoc:795`).
private def token20k : Message := tokenRequest ("".pushn 'x' 20000)
private def token65k : Message := tokenRequest ("".pushn 'x' 65536)
private def token128 : Message := tokenRequest ("".pushn 'x' 128)
private def remote16k : Classic.Config := { remoteConfig with maxPacketBytes := some 16384 }
-- A prior sender refusal takes precedence even for an in-domain packet above the cap.
#guard token20k.valid && Classic.mqttDomain "vehicle1" true token20k &&
  Classic.exceedsMqttPacketLimit remote16k token20k &&
  Classic.gate { remote16k with senders := some [] } token20k == some .authority
private def exact20kSize : Nat := Classic.mqttPacketSize "vehicle1" true token20k
#guard Classic.mqttDomain "vehicle1" true token20k &&
  exact20kSize > 16384 && token20k.bytes.length == 0
#guard Classic.gate remote16k token20k == some .negotiated
#guard match Classic.complete (Classic.send remote16k token20k) .transferred with
  | .error .negotiated => true
  | _ => false
#guard Classic.gate { remoteConfig with maxPacketBytes := some exact20kSize } token20k == none
#guard Classic.gate { remoteConfig with maxPacketBytes := some (exact20kSize - 1) }
  token20k == some .negotiated
#guard Classic.gate remote16k token65k == some .domain
#guard Classic.gate { remoteConfig with maxBytes := 64, maxPacketBytes := some 64 }
  token128 == some .negotiated
-- Variable Byte Integer header boundary: `rem = 127` uses 1 byte (`size = 129`), `rem = 128`
-- uses 2 bytes (`size = 131`); `rem = 16383` uses 2 bytes (`size = 16386`), `rem = 16384` uses 3
-- bytes (`size = 16388`).
private def tinyPub (n : Nat) : Message :=
  { id := ⟨0x03E87000, 0x8000000000000001⟩, source := ⟨"a", 1, 1, 1, 0x8000⟩, kind := .publish
    encoding := some 0, payload := some (List.replicate n 0) }
private def tinyBaseRem : Nat := Classic.mqttRemainingLength "a" false (tinyPub 0)
private def localTinyCfg : Classic.Config := { mapping := .mqttLocal, hostName := some "a" }
private def pub127 : Message := tinyPub (127 - tinyBaseRem)
private def pub128 : Message := tinyPub (128 - tinyBaseRem)
private def pub16383 : Message := tinyPub (16383 - tinyBaseRem)
private def pub16384 : Message := tinyPub (16384 - tinyBaseRem)
#guard Classic.mqttRemainingLength "a" false pub127 == 127 &&
  Classic.mqttPacketSize "a" false pub127 == 129 &&
  Classic.mqttRemainingLength "a" false pub128 == 128 &&
  Classic.mqttPacketSize "a" false pub128 == 131 &&
  Classic.gate { localTinyCfg with maxPacketBytes := some 129 } pub127 == none &&
  Classic.gate { localTinyCfg with maxPacketBytes := some 130 } pub128 == some .negotiated &&
  Classic.gate { localTinyCfg with maxPacketBytes := some 131 } pub128 == none &&
  Classic.mqttRemainingLength "a" false pub16383 == 16383 &&
  Classic.mqttPacketSize "a" false pub16383 == 16386 &&
  Classic.mqttRemainingLength "a" false pub16384 == 16384 &&
  Classic.mqttPacketSize "a" false pub16384 == 16388 &&
  Classic.gate { localTinyCfg with maxPacketBytes := some 16386 } pub16383 == none &&
  Classic.gate { localTinyCfg with maxPacketBytes := some 16387 } pub16384 == some .negotiated &&
  Classic.gate { localTinyCfg with maxPacketBytes := some 16388 } pub16384 == none
-- The emission host, not the optional matching name, fills an empty authority.
#guard Classic.topic "device1" { Classic.publication with source := ⟨"", 0x3BA, 1, 3, 0x9876⟩ } =
  "device1/3BA/1/3/9876"

/-- Fixture: a valid RPC response with a raw signed status, a present-empty token-free trace and
an opaque present payload. -/
def responseFixture : Message :=
  { id := ⟨0x044C7000, 0x8000000000000012⟩, source := ⟨"service", 3, 1, 1, 7⟩
    sink := some ⟨"client", 1, 1, 1, 0⟩, kind := .response, priority := .cs4, ttl := some 500
    requestId := some ⟨0x03E87000, 0x8000000000000011⟩, status := some (-1 : Int32)
    trace := some "", encoding := some 7, payload := some [1, 2, 3] }

-- Concrete CloudEvent and MQTT round trips through the fixture parser (contract satisfiable).
#guard (Classic.cloud responseFixture).toOption.bind
  (fun e => (Classic.uncloud Classic.fixtureParser e).toOption) = some responseFixture
#guard (Classic.mqtt "service" false responseFixture).toOption.bind
  (fun p => (Classic.unmqtt Classic.fixtureParser p).toOption) = some responseFixture
#guard (Classic.cloud Classic.publication).toOption.bind
  (fun e => (Classic.uncloud Classic.fixtureParser e).toOption) = some Classic.publication
-- Present-empty `token` stays distinct from absence through MQTT.
#guard (Classic.mqtt "vehicle1" true (tokenRequest "")).toOption.bind
  (fun p => (Classic.unmqtt Classic.fixtureParser p).toOption) = some (tokenRequest "")
-- Implicit TTL normalization: a present zero TTL is received as absent.
#guard (Classic.mqtt "device1" false { Classic.publication with ttl := some 0 }).toOption.bind
  (fun p => (Classic.unmqtt Classic.fixtureParser p).toOption) = some Classic.publication
-- Malformed and duplicate fields are refused.
#guard match Classic.cloud responseFixture with
  | .ok e => (Classic.uncloud Classic.fixtureParser
      { e with strings := e.strings ++ [("id", "x")] }).toOption.isNone
  | .error _ => false
#guard match Classic.cloud responseFixture with
  | .ok e =>
    match Classic.uncloud Classic.fixtureParser
        { e with integers := ("ttl", -1) :: e.integers.filter (·.1 != "ttl") } with
    | .error .invalidArgument => true
    | _ => false
  | .error _ => false
-- T05: Binary CloudEvent round-trips under changed or absent datacontenttype and present empty
-- bytes, preserving signed commstatus and unrelated extensions.
#guard match Classic.cloud responseFixture with
  | .ok e => (Classic.uncloud Classic.fixtureParser
      { e with strings := e.strings.map fun kv =>
          if kv.1 == "datacontenttype" then (kv.1, "application/json") else kv }).toOption ==
      some responseFixture
  | .error _ => false
#guard match Classic.cloud responseFixture with
  | .ok e => (Classic.uncloud Classic.fixtureParser
      { e with strings := e.strings.filter (·.1 != "datacontenttype") }).toOption ==
      some responseFixture
  | .error _ => false
#guard match Classic.cloud responseFixture with
  | .ok e => (Classic.uncloud Classic.fixtureParser
      { e with strings := ("customext", "ok") :: e.strings,
               integers := ("customnum", 9) :: e.integers }).toOption ==
      some responseFixture
  | .error _ => false
private def emptyBytesPub : Message :=
  { Classic.publication with encoding := some 0, payload := some [] }
#guard match Classic.cloud emptyBytesPub with
  | .ok e => (Classic.uncloud Classic.fixtureParser
      { e with strings := e.strings.filter (·.1 != "datacontenttype") }).toOption ==
      some emptyBytesPub
  | .error _ => false
-- T05: Typed CloudEvents input is rejected at the CloudInput/uncloudInput parser boundary.
#guard match Classic.cloud responseFixture with
  | .ok e =>
    match Classic.uncloudInput Classic.fixtureParser
        { strings := e.strings, integers := e.integers, data := .typed } with
    | .error .invalidArgument => true
    | _ => false
  | .error _ => false
#guard match Classic.cloud responseFixture with
  | .ok e => (Classic.uncloudInput Classic.fixtureParser
      { strings := e.strings, integers := e.integers, data := .binary [1, 2, 3] }).toOption ==
      some responseFixture
  | .error _ => false
-- T05: Wrong collection, cross-list duplicates, absent data with pformat, missing pformat, 65536.
#guard match Classic.cloud Classic.publication with
  | .ok e => (Classic.uncloud Classic.fixtureParser
      { e with strings := ("pformat", "7") :: e.strings }).toOption.isNone
  | .error _ => false
#guard match Classic.cloud Classic.publication with
  | .ok e => (Classic.uncloud Classic.fixtureParser
      { e with integers := ("pformat", 7) :: e.integers }).toOption.isNone
  | .error _ => false
#guard match Classic.cloud responseFixture with
  | .ok e => (Classic.uncloud Classic.fixtureParser
      { e with strings := ("commstatus", "-1") :: e.strings }).toOption.isNone
  | .error _ => false
#guard match Classic.cloud responseFixture with
  | .ok e => (Classic.uncloud Classic.fixtureParser
      { e with integers := ("datacontenttype", 1) :: e.integers }).toOption.isNone
  | .error _ => false
#guard match Classic.cloud responseFixture with
  | .ok e => (Classic.uncloud Classic.fixtureParser
      { e with integers :=
        ("pformat", 65536) :: e.integers.filter (·.1 != "pformat") }).toOption.isNone
  | .error _ => false
-- Data without `pformat` is inconsistent and refused.
#guard match Classic.cloud responseFixture with
  | .ok e => (Classic.uncloud Classic.fixtureParser
      { e with integers := e.integers.filter (·.1 != "pformat") }).toOption.isNone
  | .error _ => false
#guard match Classic.mqtt "service" false responseFixture with
  | .ok p => (Classic.unmqtt Classic.fixtureParser
      { p with properties := p.properties ++ [("8", "0")] }).toOption.isNone
  | .error _ => false
#guard match Classic.mqtt "service" false responseFixture with
  | .ok p => (Classic.unmqtt Classic.fixtureParser
      { p with properties := p.properties.filter (·.1 != "uP") }).toOption.isNone
  | .error _ => false

-- T04: MQTT expiry reconstruction regression guards via unmqtt / restoreTtl.
#guard match Classic.mqtt "service" false responseFixture with
  | .ok p => (Classic.unmqtt Classic.fixtureParser
      { p with properties := ("6", "0") :: p.properties.filter (·.1 != "6") }).toOption.isNone
  | .error _ => false
#guard match Classic.mqtt "device1" false Classic.publication with
  | .ok p => (Classic.unmqtt Classic.fixtureParser { p with expiry := some 0 }).toOption.isNone
  | .error _ => false
#guard match Classic.mqtt "service" false responseFixture with
  | .ok p => (Classic.unmqtt Classic.fixtureParser
      { p with properties := ("6", "01") :: p.properties.filter (·.1 != "6") }).toOption.isNone
  | .error _ => false
#guard match Classic.mqtt "service" false responseFixture with
  | .ok p => (Classic.unmqtt Classic.fixtureParser
      { p with properties := ("6", "500") :: p.properties }).toOption.isNone
  | .error _ => false
#guard match Classic.mqtt "service" false responseFixture with
  | .ok p => (Classic.unmqtt Classic.fixtureParser
      { p with properties :=
        ("6", "4294967296") :: p.properties.filter (·.1 != "6") }).toOption.isNone
  | .error _ => false
#guard match Classic.mqtt "device1" false Classic.publication with
  | .ok p => (Classic.unmqtt Classic.fixtureParser
      { p with expiry := some 4294968 }).toOption.isNone
  | .error _ => false
#guard match Classic.mqtt "service" false responseFixture with
  | .ok p => (Classic.unmqtt Classic.fixtureParser { p with expiry := some 0 }).toOption ==
      some responseFixture
  | .error _ => false
#guard match Classic.mqtt "device1" false Classic.publication with
  | .ok p => (Classic.unmqtt Classic.fixtureParser { p with expiry := none }).toOption ==
      some Classic.publication
  | .error _ => false

-- T06: Checked authority substitution across gate, mqtt, zenoh and serviceName.
private def localPub : Message :=
  { Classic.publication with source := ⟨"", 0x3BA, 1, 3, 0x9876⟩ }
private def localMethodReq : Message :=
  { tokenRequest "" with source := ⟨"client", 1, 1, 1, 0⟩, sink := some ⟨"", 3, 1, 1, 7⟩ }
private def localSrcReq : Message :=
  { tokenRequest "" with source := ⟨"", 1, 1, 1, 0⟩, sink := some ⟨"service", 3, 1, 1, 7⟩ }
#guard Classic.gate { mapping := .mqttLocal } localPub == some .domain
#guard Classic.gate { mapping := .mqttLocal, hostName := some "*" } localPub == some .domain
#guard Classic.gate { mapping := .mqttLocal, hostName := some "a+b" } localPub == some .domain
#guard Classic.gate { mapping := .mqttLocal, hostName := some "a/b" } localPub == some .domain
#guard Classic.gate { mapping := .mqttLocal, hostName := some "vehicle1" } localPub == none
#guard (Classic.mqtt "" false localPub).toOption.isNone
#guard (Classic.mqtt "*" false localPub).toOption.isNone
#guard (Classic.mqtt "a#b" false localPub).toOption.isNone
#guard (Classic.mqtt "vehicle1" false localPub).toOption.isSome
#guard Classic.gate { mapping := .zenoh } localPub == some .domain
#guard Classic.gate { mapping := .zenoh, hostName := some "*" } localPub == some .domain
#guard Classic.gate { mapping := .zenoh, hostName := some "a/b" } localPub == some .domain
#guard Classic.gate { mapping := .zenoh, hostName := some "vehicle1" } localPub == none
#guard (Classic.zenoh (fun _ => [1]) "" localPub).isNone
#guard (Classic.zenoh (fun _ => [1]) "*" localPub).isNone
#guard (Classic.zenoh (fun _ => [1]) "a+b" localPub).isNone
#guard (Classic.zenoh (fun _ => [1]) "vehicle1" localPub).isSome
#guard Classic.gate { mapping := .iceoryx } localPub == some .domain
#guard Classic.gate { mapping := .iceoryx } localMethodReq == some .domain
#guard Classic.gate { mapping := .iceoryx } localSrcReq == none
#guard (Classic.serviceName "" localPub).isNone
#guard (Classic.serviceName "*" localPub).isNone
#guard (Classic.serviceName "a/b" localPub).isNone
#guard (Classic.serviceName "" localMethodReq).isNone
#guard Classic.serviceName "" localSrcReq == some "up/service/3/1/1/7"
#guard Classic.serviceName "vehicle1" localPub == some "up/vehicle1/3BA/1/3/9876"
#guard Classic.serviceName "vehicle1" localMethodReq == some "up/vehicle1/3/1/1/7"
-- Remote MQTT still refuses missing or wildcard original sink even with a valid local host.
#guard Classic.gate remoteConfig Classic.publication == some .domain
#guard (Classic.mqtt "vehicle1" true localMethodReq).toOption.isNone

-- Padded decimal Content Type, permission (7) and commstatus (8) accepted through unmqtt,
-- while malformed text, overflow, presence mismatch and padded TTL (6) are rejected.
private def unmqttWithCt (m : Message) (ct : Option String) (body : Bytes) : Option Message := do
  let p ← (Classic.mqtt "service" false m).toOption
  (Classic.unmqtt Classic.fixtureParser { p with contentType := ct, body }).toOption
private def unmqttWithProp (m : Message) (k v : String) : Option Message := do
  let p ← (Classic.mqtt "local" false m).toOption
  let xs := p.properties.map fun (key, t) => (key, if key == k then v else t)
  (Classic.unmqtt Classic.fixtureParser { p with properties := xs }).toOption
private def permReq : Message := { tokenRequest "t" with permission := some 7 }
#guard unmqttWithCt responseFixture (some "7") [1, 2, 3] == some responseFixture
#guard unmqttWithCt responseFixture (some "07") [1, 2, 3] == some responseFixture
#guard unmqttWithCt responseFixture none [1, 2, 3] == none
#guard unmqttWithCt responseFixture (some "65536") [1, 2, 3] == none
#guard unmqttWithCt responseFixture (some "-1") [1, 2, 3] == none
#guard unmqttWithCt responseFixture (some "+7") [1, 2, 3] == none
#guard unmqttWithCt responseFixture (some "0x7") [1, 2, 3] == none
#guard unmqttWithCt responseFixture (some "") [1, 2, 3] == none
#guard (unmqttWithCt Classic.publication (some "0") []).any
  (fun m => m.payload == some [] && m.encoding == some 0)
#guard (unmqttWithCt Classic.publication (some "00") []).any
  (fun m => m.payload == some [] && m.encoding == some 0)
#guard (unmqttWithCt Classic.publication (some "65535") []).any
  (fun m => m.payload == some [] && m.encoding == some 65535)
#guard unmqttWithCt Classic.publication (some "65536") [] == none
#guard unmqttWithProp permReq "7" "7" == some permReq
#guard unmqttWithProp permReq "7" "07" == some permReq
#guard unmqttWithProp permReq "7" "+7" == none
#guard unmqttWithProp permReq "7" "-1" == none
#guard unmqttWithProp permReq "7" "4294967296" == none
#guard unmqttWithProp responseFixture "8" "-1" == some responseFixture
#guard unmqttWithProp responseFixture "8" "-01" == some responseFixture
#guard unmqttWithProp responseFixture "8" "07" ==
  some { responseFixture with status := some (7 : Int32) }
#guard unmqttWithProp responseFixture "8" "00" ==
  some { responseFixture with status := some (0 : Int32) }
#guard unmqttWithProp responseFixture "8" "-0" ==
  some { responseFixture with status := some (0 : Int32) }
#guard unmqttWithProp responseFixture "8" "2147483648" == none
#guard unmqttWithProp responseFixture "8" "-2147483649" == none
#guard unmqttWithProp responseFixture "8" "+1" == none
#guard unmqttWithProp responseFixture "8" "0x1" == none
#guard unmqttWithProp responseFixture "6" "0500" == none
#guard Classic.restoreTtl ["07"] (some 1) == none

-- Check invalid kind with valid priority, non-empty token three-way control, and
-- emitted vs non-emitted `[v1.a+b]` under MQTT local and remote mappings.
#guard UPProtocol.Basics.priorityInDomain 2 && decodeRawKindPriority? 5 2 == none
#guard ((Classic.mqtt "local" false (tokenRequest "t")).toOption.bind
  (·.properties.lookup "10")) == some "t"
private def badAuthPublish : Message :=
  { Classic.publication with sink := some (authorityOnly "[v1.a+b]") }
private def badAuthInvalid : Message :=
  { Classic.publication with source := { Classic.publication.source with authority := "[v1.a+b]" }
                             encoding := some 0, payload := none }
#guard badAuthPublish.valid &&
  Classic.gate { mapping := .mqttLocal, hostName := some "device1" } badAuthPublish == none &&
  Classic.gate remoteConfig badAuthPublish == some .domain &&
  Classic.gate { mapping := .mqttLocal, hostName := some "device1" } badAuthInvalid ==
    some .validation

-- Check IPvFuture `[v1.a+b]` guards across Zenoh, iceoryx2, and MQTT 5 (both
-- direct and substituted authorities, and Topic Filter rejection without broadening).
private def ipvFutureLit : String := "[v1.a+b]"
private def ipvFutureDirect : Message :=
  { Classic.publication with
    source := { Classic.publication.source with authority := ipvFutureLit } }
#guard host ipvFutureLit && Classic.hostNameOk ipvFutureLit && !Classic.mqttHostOk ipvFutureLit
#guard [Classic.Mapping.zenoh, .iceoryx].all fun p =>
  let c : Classic.Config := { mapping := p, hostName := some ipvFutureLit }
  (Classic.configure c).isSome && Classic.gate c localPub == none &&
  Classic.gate c ipvFutureDirect == none
#guard [Classic.Mapping.mqttLocal, .mqttRemote].all fun p =>
  let c : Classic.Config := { mapping := p, hostName := some ipvFutureLit }
  (Classic.configure c).isNone && Classic.gate c localPub == some .domain &&
  Classic.gate c ipvFutureDirect == some .domain
#guard (Classic.zenoh (fun _ => [1]) ipvFutureLit localPub).map Classic.Resource.key ==
  some "up/[v1.a+b]/3BA/1/3/9876/{}/{}/{}/{}/{}"
#guard (Classic.zenoh (fun _ => [1]) "device1" ipvFutureDirect).map Classic.Resource.key ==
  some "up/[v1.a+b]/3BA/1/3/9876/{}/{}/{}/{}/{}"
#guard Classic.serviceName ipvFutureLit localPub == some "up/[v1.a+b]/3BA/1/3/9876"
#guard Classic.serviceName "device1" ipvFutureDirect == some "up/[v1.a+b]/3BA/1/3/9876"
#guard match Classic.mqtt ipvFutureLit false localPub with
  | .error .outOfRange => true | _ => false
#guard match Classic.mqtt "device1" false ipvFutureDirect with
  | .error .outOfRange => true | _ => false
#guard Classic.mqttLocalFilters ipvFutureLit ⟨⟨"", 0x3BA, 1, 3, 0x9876⟩, none⟩ == none
#guard Classic.mqttLocalFilters "device1" ⟨⟨ipvFutureLit, 0x3BA, 1, 3, 0x9876⟩, none⟩ == none
#guard Classic.mqttRemoteFilter ipvFutureLit == none

-- Isolate the authority failure with an eligible directed sink and two positive controls.
private def directedSource (a : String) : Message :=
  let req := tokenRequest "ok"
  { req with source := { req.source with authority := a } }
#guard [directedSource ipvFutureLit, directedSource ""].all fun m =>
  m.valid && Classic.mqttRemoteEligible m
#guard Classic.gate remoteConfig (directedSource ipvFutureLit) == some .domain &&
  Classic.gate { remoteConfig with hostName := some ipvFutureLit } (directedSource "") ==
    some .domain &&
  Classic.gate remoteConfig (directedSource "[v1.a-b]") == none &&
  Classic.gate remoteConfig (directedSource "") == none
#guard (Classic.mqtt "vehicle1" true (directedSource ipvFutureLit)).toOption.isNone &&
  (Classic.mqtt ipvFutureLit true (directedSource "")).toOption.isNone &&
  (Classic.mqtt "vehicle1" true (directedSource "")).toOption.any (·.target == "vehicle1/backend")

-- Substitution checks only the source here. Eligibility separately rejects the raw sink.
private def emptyRemoteSink : Message :=
  { tokenRequest "ok" with sink := some ⟨"",0xAB,1,1,2⟩ }
#guard emptyRemoteSink.valid && Classic.substitutionOk .mqttRemote "vehicle1" emptyRemoteSink &&
  Classic.substitutedAddresses .mqttRemote emptyRemoteSink == [emptyRemoteSink.source] &&
  Classic.mqttAuthorities "vehicle1" true emptyRemoteSink == ["vehicle1",""] &&
  Classic.mqttTarget "vehicle1" true emptyRemoteSink == "vehicle1/" &&
  !Classic.mqttRemoteEligible emptyRemoteSink &&
  Classic.gate remoteConfig emptyRemoteSink == some .domain

-- T07: Transport traceValid / traceValidWith / Message.validWith regression checks.
#guard traceValidWith (fun _ ext => ext.isNone)
  "01-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01" = true
#guard traceValidWith (fun _ ext => ext.isNone)
  "01-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01-" = false
#guard traceValid "00-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01-ext" = false
#guard traceValid "01-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01-a\nb" = false
#guard traceValid "00-00000000000000000000000000000000-00f067aa0ba902b7-01" = false
#guard traceValid "00-4bf92f3577b34da6a3ce929d0e0e4736-0000000000000000-01" = false
#guard ({ Classic.publication with
  trace := some "01-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01" }).validWith
  (fun _ ext => ext.isNone) = true
#guard ({ Classic.publication with
  trace := some "01-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01-" }).validWith
  (fun _ ext => ext.isNone) = false

end UPProtocol.Transport

namespace UPProtocol.Transport.Classic.Broker

/-- Installation enforces the UTF-8 byte bound on every role. -/
theorem bounded_name (name : String) (m : Message) (x : String) (h : iceName name m = some x) :
    x.utf8ByteSize ≤ 255 := by
  simp [iceName, Option.filter_eq_some_iff] at h
  exact h.2

/-- The actual attachment must reconstruct the exact submitted key. -/
theorem admitted_key (host : String) (g n : Nat) (r : Resource) (parse : Bytes → Option Message)
    (m : Message) (h : admitPut host true g g n r parse = some m) :
    putKey host m = some r.key ∧ m.fresh n = true := by
  simp [admitPut, guard, bind, Option.bind] at h
  split at h <;> simp_all
  split at h <;> simp_all

/-- Invalid generation stops processing before the attributes parser. -/
theorem stale_put (h : String) (a b n : Nat) (r : Resource) (f : Bytes → Option Message)
    (ne : a ≠ b) : admitPut h true a b n r f = none := by simp [admitPut, ne, guard]

/-- A five-segment expression cannot be a compiled full key. -/
theorem shape_required (p k : List String) (n c : Nat) (bad : p.length ≠ 11) :
    compiledMatch p k n c = false := by simp [compiledMatch, keyShape, bad]

/-- Delimiter injection cannot pass the literal host gate. -/
theorem literal_host (s : String) (h : zenohHostOk s) : hostNameOk s = true := by
  simp [zenohHostOk] at h
  exact h.1

/-- Cancellation is independent of available capacity. -/
theorem cancel_first (p : UPriority) (n cap : Nat) (b : Bool) :
    congestion p n cap b true = .stopped := by simp [congestion]

/-- No implicit copy fallback after a refused loan. -/
theorem slab_refusal (a b : Bytes) (n k cap : Nat) (p t l : Bool)
    (h : (replaceSlab a b n k cap p t l).1 = false) :
    (replaceSlab a b n k cap p t l).2 = a := by
  unfold replaceSlab at *
  split <;> simp_all

/-- Strict transport uses the complete canonical property set. -/
theorem strict_emit (h : String) (r : Bool) (m : Message) :
    publishPacket .strict h r m = mqtt h r m := by
  unfold publishPacket
  cases mqtt h r m <;> rfl

/-- Unaccompanied seconds never trigger reconstruction in strict mode. -/
theorem strict_ttl (s : Nat) : ttlReceipt .strict [] (some s) = none := by
  simp [ttlReceipt, guard]

/-- Text rejected by MQTT cannot be used as an admitted string. -/
theorem text_domain (s : String) (ok : mqttText s) : mqttStringOk s = true := by
  simp [mqttText] at ok
  exact ok.1

/-- No decoding after physical packet or backing refusal. -/
theorem envelope_first (parser : TextParser) (d : Dialect) (h receiver : String) (r : Bool)
    (p : Packet) (q : Nat) (i f : Option Nat) (cap n t : Nat)
    (bad : packetExtent p q i f cap n = none) :
    receivePacket parser d h receiver r p q i f cap n t = .error .outOfRange := by
  simp [receivePacket, bad]
  rfl

/-- Stale ACKs cannot settle an unrelated attempt. -/
theorem stale_ack (a : Attempt) (e p k r : Nat) (h : e ≠ a.epoch) :
    acknowledgedStep a e p k r = none := by simp [acknowledgedStep, guard, h]

/-- A negative SUBACK cannot install a listener. -/
theorem insufficient (s : Session) (f : String) (i n g : Nat) (a b c d e u : Bool)
    (h : g < n) : grantFilter s f i n g a b c d e u = none := by
  simp [grantFilter, guard, Nat.not_le.mpr h]

/-- Shutdown cancels reconnect even when retries remain. -/
theorem closed_retry (a b c d e : Nat) (r : Bool) : retryAt a b c d e true r = none := by
  simp [retryAt]

private def key := "up/device1/3BA/1/3/9876/{}/{}/{}/{}/{}"
private def put : Resource := ⟨key,[1,8],"DATA_LOW",[]⟩
private def packet : Packet :=
  ⟨topic "" publication,properties publication,none,none,none,[]⟩
#guard putKey "" publication == some key
#guard admitPut "" true 1 1 1000 put (fun _ => some publication) == some publication
#guard admitPut "" false 1 1 1000 put (fun _ => some publication) == none
#guard admitPut "" true 1 1 1000 { put with key := "bad" } (fun _ => some publication) == none
#guard admitPut "" true 1 1 1000 { put with attachment := [1] } (fun _ => some publication) == none
#guard compiledMatch (key.splitOn "/") (key.splitOn "/") 0 1
#guard !compiledMatch ["up","**"] (key.splitOn "/") 0 1
#guard !zenohHostOk "a/*"
#guard congestion .cs6 0 1 false false == .queued 1
#guard congestion .unspecified 0 1 false false == .queued 6
#guard congestion .cs0 1 1 true false == .blocked && congestion .cs0 1 1 false false == .dropped
#guard ttlReceipt .strict ["1001"] (some 0) == some (1001,false)
#guard ttlReceipt .legacy [] (some 4294968) == none
#guard ttlReceipt .legacy [] (some 1) == some (1000,true)
#guard ttlReceipt .strict ["1000","1000"] (some 1) == none
#guard packetExtent packet 1 none none 1024 1024 == none
#guard packetExtent packet 0 none none 1024 1024 == some (mqttPacketSize "" false publication)
#guard acknowledgedStep ⟨1,1,.puback⟩ 1 1 4 0x95 == none
#guard acknowledgedStep ⟨1,1,.puback⟩ 1 1 4 0x96 == none
#guard acknowledgedStep ⟨1,1,.puback⟩ 1 1 4 0x87 == some ⟨1,1,.refused 0x87⟩
#guard acknowledgedStep ⟨1,1,.pubrec⟩ 1 1 5 0 == some ⟨1,1,.pubcomp false⟩
#guard retryAt 0 10 10 1 0x87 false false == none && retryAt 0 10 10 1 0x8E false true == none

/-- MQTT QoS cannot exceed two even under unlimited negotiated packet sizes. -/
theorem unsupported_qos (p : Packet) (q : Nat) (id f : Option Nat) (n b : Nat) (bad : 2 < q) :
    packetExtent p q id f n b = none := by
  simp [packetExtent, guard, Nat.not_le.mpr bad]

private def receiveTest (p : Packet) (now : Nat) :=
  receivePacket fixtureParser .strict "" "" false p 0 none none 1024 1024 now

#guard match receivePacket fixtureParser .strict "" "" false { packet with target := "foreign" }
    0 none none 1024 1024 1000 with
  | .error .invalidArgument => true
  | _ => false
#guard match receivePacket fixtureParser .strict "" "" false
    { packet with properties := packet.properties ++ [("6","1")], expiry := some 1 }
    0 none none 1024 1024 1002 with
  | .error .deadlineExceeded => true
  | _ => false
#guard match receiveTest packet 1000 with
  | .ok x => x == publication
  | .error .invalidArgument => false
  | _ => false

/-- A lost link cannot expose a new publish. -/
theorem offline_send (c : Connection) (q i now n : Nat) (off : c.session.connected = false) :
    startPublish c q i now n = none := by simp [startPublish, off, guard]

/-- A refusal for a stale attempt cannot discharge a live request. -/
theorem stale_settlement (c : Connection) (e p k r n d : Nat) (old : c.epoch ≠ e) :
    settlePublish c e p k r n d = none := by simp [settlePublish, old, guard]

/-- Lost ACKs do not imply terminal failure or success. -/
theorem ping_uncertain (c : Connection) (now : Nat) :
    (pingTick c now).pending = c.pending := by unfold pingTick; split <;> rfl

/-- No reconnect after close, even before the last callback returns. -/
theorem no_reconnect (c : Connection) (p w s : Bool) :
    ∀ t n, recoverSession (closeLink c).1 p w s t n = none := by
  simp [recoverSession, closeLink, guard]

/-- A connected session never advances its epoch by replay. -/
theorem connected_refusal (c : Connection) (p w s : Bool) (t n : Nat)
    (live : c.session.connected) : recoverSession c p w s t n = none := by
  simp [recoverSession, live, guard]

/-- Successful PUBCOMP transfers the exact PUBREC observation, including after an epoch bump. -/
theorem pubcomp_success (e p : Nat) (zero : Bool) (lo : 0 < p) (hi : p < 65536) :
    acknowledgedStep ⟨e,p,.pubcomp zero⟩ e p 7 0 = some ⟨e,p,.done zero⟩ := by
  simp [acknowledgedStep,guard,lo,hi]

/-- Resumption changes only the epoch of each replayed attempt. -/
theorem replay_phases (c d : Connection) (w s : Bool) (t n : Nat) (xs ys : List Attempt)
    (acts : SubscriptionActions) (ok : recoverSession c true w s t n = some (d,xs,ys,acts)) :
    xs = c.pending.map (fun a => {a with epoch := c.epoch + 1}) ∧ d.pending = xs := by
  simp [recoverSession, guard] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  simp at ok
  obtain ⟨rfl,rfl,_,_⟩ := ok
  exact ⟨rfl,rfl⟩

/-- A duplicate delivery cannot reserve a second callback. -/
theorem duplicate_suppressed (c : Connection) (p n : Nat) (dup : Bool)
    (old : (c.received.lookup p).isSome) :
    incomingOnce c p n dup = (false,c) := by simp [incomingOnce, old]

private def connection : Connection :=
  ⟨{ cleanStart := false, sessionExpiry := 20, connected := true },1,[],[],[],some 10,false,0⟩
private def q1 := { connection with pending := [⟨1,1,.puback⟩,⟨1,2,.pubrec⟩] }
#guard (pingTick q1 11).pending == q1.pending && !(pingTick q1 11).session.connected
#guard (recoverSession (pingTick q1 11) true true true 11 12).map
  (fun x => x.2.1.map Attempt.packet) ==
  some [1,2]
#guard (recoverSession (pingTick q1 11) false true true 11 12).map
  (fun x => x.2.2.1) == some q1.pending
#guard (settlePublish q1 1 1 4 0 2 3).bind (fun x => startPublish x.2 1 1 5 4) == none
#guard (startPublish connection 0 0 0 0) == some connection
#guard !(closeLink { q1 with callbacks := 1 }).2
#guard !(incomingOnce (incomingOnce connection 1 4 false).2 1 4 true).1

/-- Admission cannot erase pending inbound work. -/
theorem independent_rx (s : Scheduler) (h : String) (g n : Nat) (b c : Bool) (m : Message) :
    (enqueuePut s h g n b c m).2.inbound = s.inbound := by
  unfold enqueuePut
  dsimp only
  split <;> rfl

/-- Unregister fences both input and output. -/
theorem fenced_pump (s : Scheduler) (g : Nat) (h : s.closed) :
    dispatchInbound s g = none ∧ flushOne s = none := by
  simp [dispatchInbound,flushOne,guard,h]

/-- A lesser grant forbids emission or an implicit QoS downgrade. -/
theorem no_downgrade (c : Connection) (d : Dialect) (h : String) (r : Bool) (m : Message)
    (q g i t k n b : Nat) (f : Option Nat) (small : g < q) :
    prepareWrite c d h r m q g i t k n b f = .error .unimplemented := by
  simp [prepareWrite,small]
  rfl

/-- A broker reporting a session at or after expiry cannot authorize replay. -/
theorem session_expired (c : Connection) (w s : Bool) (t n : Nat)
    (finite : c.session.sessionExpiry.toNat < 0xFFFFFFFF)
    (h : t + 1000 * c.session.sessionExpiry.toNat ≤ n) :
    recoverSession c true w s t n = none := by
  simp [recoverSession,guard,Nat.ne_of_lt finite,Nat.not_lt.mpr h]

private def completeReplay (recCode compCode : Nat) : Option Phase := do
  let (_,sent) ← settlePublish q1 1 2 5 recCode 2 0
  let (link,_,_,_) ← recoverSession (pingTick sent 11) true true true 11 12
  let (outcome,_) ← settlePublish link 2 2 7 compCode 13 0
  return outcome
#guard completeReplay 0 0 == some (.done false)
#guard completeReplay 0x10 0 == some (.done true)
#guard completeReplay 0x10 0x92 == some (.refused 0x92)
#guard (recoverSession q1 true true true 0 1).isNone
private def timedReplay (expiry : UInt32) (now : Nat) :=
  recoverSession {pingTick q1 11 with session.sessionExpiry := expiry} true true true 11 now
#guard (timedReplay 0 11).isNone
#guard (timedReplay 0xFFFFFFFE (10+1000*0xFFFFFFFE)).isSome &&
  (timedReplay 0xFFFFFFFE (11+1000*0xFFFFFFFE)).isNone
#guard (timedReplay 0xFFFFFFFF (12+1000*0xFFFFFFFF)).isSome
private def jobs : Scheduler := ⟨1,false,[(6,publication)],0,[publication]⟩
#guard (enqueuePut jobs "" 1 1 true false publication).1 == .blocked
#guard (enqueuePut jobs "" 1 1 false false publication).2.dropped == 1
#guard (dispatchInbound (enqueuePut jobs "" 1 1 true false publication).2 1).map Prod.fst ==
  some publication
#guard (flushOne jobs).map (·.2.jobs) == some []
#guard (enqueuePut jobs "" 1 1 true true publication).2 == jobs
#guard ([.cs0,.cs1,.cs2,.cs3,.cs4,.cs5,.cs6] : List UPriority).map
  (fun p => congestion p 0 1 false false) ==
    [7,6,5,4,3,2,1].map Offer.queued
#guard packetExtent {packet with body := [0xC0,0x80]} 0 none (some 1) 200 200 == none
#guard packetExtent packet 2 (some 1) (some 0) 1024 1024 ==
  some (mqttPacketSize "" false publication + 4)
#guard match prepareWrite connection .strict "" false publication 1 1 1 1000 2 1024 1 none with
  | .error .outOfRange => true
  | _ => false
#guard match prepareWrite connection .strict "" false publication 1 1 1 1000 0 1024 1024 none with
  | .error .resourceExhausted => true
  | _ => false
#guard match prepareWrite connection .strict "" false {publication with ttl := some 1}
    1 1 1 1002 2 1024 1024 none with
  | .error .deadlineExceeded => true
  | _ => false
#guard (recoverSession (pingTick q1 11) true true true 11 20010).isSome
#guard (recoverSession (pingTick q1 11) true true true 11 20011).isNone
#guard (recoverSession (pingTick q1 11) false true true 11 20011).map
  (fun x => x.2.2.1) == some q1.pending

/-- A successful packet measurement respects both the broker and the writable buffer. -/
theorem measured_bounds (p : Packet) (q : Nat) (id pfi : Option Nat) (limit backing n : Nat)
    (h : packetExtent p q id pfi limit backing = some n) : n ≤ limit ∧ n ≤ backing := by
  have bounds (ok : Bool) (remaining size : Nat)
      (okRun : (do
        guard ok
        guard (remaining ≤ 268435455 && size ≤ limit && size ≤ backing)
        return size : Option Nat) = some n) : n ≤ limit ∧ n ≤ backing := by
    by_cases a : ok
    · simp [guard, a] at okRun
      split at okRun
      · rename_i good
        cases okRun
        exact ⟨good.1.2,good.2⟩
      · contradiction
    · simp [guard, a] at okRun
      contradiction
  unfold packetExtent at h
  exact bounds _ _ _ h

/-- A receiver may observe replacement only if all three loan requirements are present. -/
theorem slab_requirements (a b : Bytes) (n k cap : Nat) (p t l : Bool)
    (h : (replaceSlab a b n k cap p t l).1 = true) :
    p = true ∧ t = true ∧ l = true ∧ n ≤ cap ∧ b.length = n := by
  unfold replaceSlab at h
  split at h
  · rename_i ok
    simp at ok
    exact ⟨ok.1.1.1.1.1.1,ok.1.1.1.1.1.2,ok.1.1.1.1.2,ok.1.2,ok.2⟩
  · contradiction

#guard replaceSlab [7] [2,3] 2 8 2 true true true == (true,[2,3])
#guard replaceSlab [7] [2,3] 2 8 2 true false true == (false,[7])
#guard replaceSlab [7] [2,3] 2 8 2 true true false == (false,[7])
#guard replaceSlab [7] [2,3] 2 8 2 false true true == (false,[7])
#guard replaceSlab [7] [2,3] 3 8 2 true true true == (false,[7])

/-- Stale link completions cannot affect a resumed or replacement session. -/
theorem stale_inbound (c : Connection) (e p : Nat) (h : e ≠ c.epoch) (w : Bool) :
    incomingRel c e p = c ∧ incomingComp c e p w = c := by
  simp [incomingRel, incomingComp, Ne.symm h]

/-- An incomplete PUBCOMP write leaves the inbound PID owned. -/
theorem failed_comp (c : Connection) (e p : Nat) : incomingComp c e p false = c := by
  simp [incomingComp]

private theorem lookup_filter_ne_none (xs : List (String × Nat)) (f : String) :
    (xs.filter (·.1 != f)).lookup f = none := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨k, v⟩
    by_cases hx : k = f
    · subst hx; simp [ih]
    · have hne : (f == k) = false := beq_false_of_ne (Ne.symm hx)
      simp [List.lookup, hx, hne, ih]

private theorem lookup_eq_none_of_forall_ne (xs : List (String × Nat)) (f : String)
    (h : ∀ p ∈ xs, p.1 ≠ f) : xs.lookup f = none := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨k, v⟩
    have hne : (f == k) = false := beq_false_of_ne (Ne.symm (h (k, v) List.mem_cons_self))
    simp [List.lookup, hne, ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]

private theorem syncFilters_connected_actions (s : Session) (filters : List String)
    (live : s.connected = true) :
    let t : Session := { s with active := filters.eraseDups }
    (s.syncFilters filters).2 =
      { subscribe := t.pendingSubscribe.filter fun x => (t.issuedSubscribe.lookup x).isNone
        unsubscribe :=
          t.pendingUnsubscribe.filter fun x => (t.issuedUnsubscribe.lookup x).isNone } := by
  unfold Session.syncFilters
  simp [live]
  rfl

/-- Positive settlement via `ackSubscribe` or `ackUnsubscribe` clears `f` from `downgraded`
alongside its outstanding ticket. -/
theorem ack_clears_downgraded (s : Session) (f : String) (id : Nat)
    (live : s.connected = true) :
    (s.issuedSubscribe.lookup f = some id →
      f ∈ (s.ackSubscribe f id).acknowledged ∧
      f ∉ (s.ackSubscribe f id).downgraded ∧
      (s.ackSubscribe f id).issuedSubscribe.lookup f = none) ∧
    (s.issuedUnsubscribe.lookup f = some id →
      f ∉ (s.ackUnsubscribe f id).acknowledged ∧
      f ∉ (s.ackUnsubscribe f id).downgraded ∧
      (s.ackUnsubscribe f id).issuedUnsubscribe.lookup f = none) := by
  constructor
  · intro hit
    simp [Session.ackSubscribe, live, hit, lookup_filter_ne_none, List.mem_eraseDups]
  · intro hit
    simp [Session.ackUnsubscribe, live, hit, lookup_filter_ne_none]

/-- Rejecting an active in-flight SUBSCRIBE always clears `issuedSubscribe` and preserves
`issuedUnsubscribe`. A broker-installed rejection (`brokerInstalled = true`) removes `f`
from `acknowledged` and records it in `downgraded` (hence `uncertain`); a negative rejection
(`brokerInstalled = false`) leaves `acknowledged` and `downgraded` unchanged. -/
theorem rejectSubscribe_clears_issued (s : Session) (f : String) (id : Nat)
    (brokerInstalled : Bool) (live : s.connected = true)
    (hit : s.issuedSubscribe.lookup f = some id) :
    let s' := s.rejectSubscribe f id brokerInstalled
    s'.issuedSubscribe.lookup f = none ∧
    s'.issuedUnsubscribe = s.issuedUnsubscribe ∧
    (brokerInstalled = true →
      f ∉ s'.acknowledged ∧ f ∈ s'.downgraded ∧ f ∈ s'.uncertain) ∧
    (brokerInstalled = false →
      s'.acknowledged = s.acknowledged ∧ s'.downgraded = s.downgraded) := by
  cases brokerInstalled <;>
    simp [Session.rejectSubscribe, Session.uncertain, live, hit, lookup_filter_ne_none,
      List.mem_eraseDups]

/-- An offline or stale rejected SUBACK leaves the session state unchanged. -/
theorem rejectSubscribe_stale_noop (s : Session) (f : String) (id : Nat)
    (brokerInstalled : Bool)
    (stale : s.connected = false ∨ s.issuedSubscribe.lookup f ≠ some id) :
    s.rejectSubscribe f id brokerInstalled = s := by
  rcases stale with h | h <;> simp [Session.rejectSubscribe, h]

/-- Stale or offline SUBACKs are ignored by `settleSubscribe`. -/
theorem settleSubscribe_stale_none (s : Session) (f : String) (id minQos grant : Nat)
    (hs nl wa sa ia ui : Bool)
    (stale : s.connected = false ∨ s.issuedSubscribe.lookup f ≠ some id) :
    settleSubscribe s f id minQos grant hs nl wa sa ia ui = none := by
  rcases stale with h | h <;> simp [settleSubscribe, guard, h]

/-- Reason codes outside OASIS MQTT 5.0 §3.9.3 Table 3-8 (`0x00..0x02` and
`subackRefusals`) are rejected by `settleSubscribe`. -/
theorem settleSubscribe_invalid_reason_none (s : Session) (f : String) (id minQos grant : Nat)
    (hs nl wa sa ia ui : Bool)
    (bad : !(grant ≤ 2 || subackRefusals.contains grant)) :
    settleSubscribe s f id minQos grant hs nl wa sa ia ui = none := by
  simp at bad
  simp [settleSubscribe, guard, Nat.not_le.mpr bad.1, bad.2]

/-- Settling a positive-but-unusable SUBACK (`grant ≤ 2`, failing local QoS or capability
checks) clears `issuedSubscribe`, removes `f` from `acknowledged`, records `f` in `downgraded`
(`⊆ uncertain`), preserves the Ghost Broker `known` invariant after the broker installs `f`,
retries `SUBSCRIBE(f)` while wanted, and emits `UNSUBSCRIBE(f)` both online (when no
simultaneous UNSUBSCRIBE ticket exists for `f`) and on `Session Present = true` reconnect
once removed. -/
theorem settleSubscribe_downgraded_preserves_known (s : Session) (broker : List String)
    (f : String) (id minQos grant : Nat) (hs nl wa sa ia ui : Bool)
    (live : s.connected = true) (hit : s.issuedSubscribe.lookup f = some id)
    (pos : grant ≤ 2)
    (fail : grantFilter s f id minQos grant hs nl wa sa ia ui = none)
    (known : ∀ x ∉ s.uncertain, x ∈ broker ↔ x ∈ s.acknowledged) :
    let s' := s.rejectSubscribe f id true
    settleSubscribe s f id minQos grant hs nl wa sa ia ui = some (false, s') ∧
    f ∉ s'.acknowledged ∧ f ∈ s'.downgraded ∧ f ∈ s'.uncertain ∧
    s'.issuedSubscribe.lookup f = none ∧
    (∀ x ∉ s'.uncertain, x ∈ (broker ++ [f]).eraseDups ↔ x ∈ s'.acknowledged) ∧
    (∀ filters, f ∈ filters → f ∈ (s'.syncFilters filters).2.subscribe) ∧
    (∀ filters, (∀ p ∈ s.issuedUnsubscribe, p.1 ≠ f) → f ∉ filters →
      f ∈ (s'.syncFilters filters).2.unsubscribe) ∧
    (∀ filters, f ∉ filters →
      f ∈ (reconnect (s'.disconnect.syncFilters filters).1 true).2.unsubscribe) := by
  let s' := s.rejectSubscribe f id true
  have ⟨hnone, hunsub, hpos, _⟩ := rejectSubscribe_clears_issued s f id true live hit
  obtain ⟨hnotAck, hdown, hunc⟩ := hpos rfl
  have hnone' : s'.issuedSubscribe.lookup f = none := hnone
  have hnotAck' : f ∉ s'.acknowledged := hnotAck
  have hunc' : f ∈ s'.uncertain := hunc
  have hlive' : s'.connected = true := by
    simp [s', Session.rejectSubscribe, live, hit]
  refine ⟨by simp [settleSubscribe, guard, live, hit, pos, fail], hnotAck, hdown, hunc, hnone,
    ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hne : x ≠ f := by intro h; subst h; exact hx hunc'
    have hxOld : x ∉ s.uncertain := by
      intro hmem
      apply hx
      simp only [Session.uncertain, Session.rejectSubscribe, live, hit, beq_self_eq_true,
        Bool.and_self, ↓reduceIte, List.map_append, List.mem_append, List.mem_map,
        List.mem_filter, bne_iff_ne, Prod.exists, List.mem_eraseDups, List.mem_singleton] at hmem ⊢
      rcases hmem with (⟨a, b, hab, rfl⟩ | ⟨a, b, hab, rfl⟩) | hdm
      · exact Or.inl (Or.inl ⟨a, b, ⟨hab, hne⟩, rfl⟩)
      · exact Or.inl (Or.inr ⟨a, b, hab, rfl⟩)
      · exact Or.inr (Or.inl hdm)
    have hknown := known x hxOld
    simp [Session.rejectSubscribe, live, hit, List.mem_eraseDups, hne, hknown]
  · intro filters hmem
    rw [syncFilters_connected_actions s' filters hlive']
    simp [Session.pendingSubscribe, Session.required, reconcileFilters, List.mem_eraseDups,
      hmem, hnotAck', hnone']
  · intro filters noUnsub hnotMem
    rw [syncFilters_connected_actions s' filters hlive']
    have hunsubNone : s'.issuedUnsubscribe.lookup f = none := by
      rw [show s'.issuedUnsubscribe = s.issuedUnsubscribe from hunsub]
      exact lookup_eq_none_of_forall_ne s.issuedUnsubscribe f noUnsub
    have htUnc : f ∈ ({ s' with active := filters.eraseDups } : Session).uncertain := hunc'
    simp [Session.pendingUnsubscribe, Session.required, reconcileFilters, List.mem_eraseDups,
      hnotMem, htUnc, hunsubNone]
  · intro filters hnotMem
    have hrec := (reconnect_session_present_mem (s'.disconnect.syncFilters filters).1 f).2
    rw [hrec]
    have hact : (s'.disconnect.syncFilters filters).1.active = filters.eraseDups := rfl
    have huncOff : (s'.disconnect.syncFilters filters).1.uncertain = s'.uncertain := rfl
    simp [hact, huncOff, List.mem_eraseDups, hnotMem, hunc']

/-- Settling a negative OASIS MQTT 5.0 §3.9.3 SUBACK (`subackRefusals`) clears
`issuedSubscribe`, preserves `acknowledged` and `downgraded` unchanged (per OASIS MQTT 5.0
§3.8.4), and preserves the Ghost Broker `known` invariant without modifying the broker set.
Fresh filters retry while wanted and emit no spurious `UNSUBSCRIBE(f)` on removal; previously
`acknowledged` or `downgraded` filters retain `UNSUBSCRIBE(f)` cleanup both online and on
`Session Present = true` reconnect (and `downgraded` filters also retry `SUBSCRIBE(f)` while
wanted). -/
theorem settleSubscribe_negative_preserves_known (s : Session) (broker : List String)
    (f : String) (id minQos grant : Nat) (hs nl wa sa ia ui : Bool)
    (live : s.connected = true) (hit : s.issuedSubscribe.lookup f = some id)
    (refused : subackRefusals.contains grant = true)
    (known : ∀ x ∉ s.uncertain, x ∈ broker ↔ x ∈ s.acknowledged)
    (hF : f ∈ s.downgraded ∨ (f ∈ broker ↔ f ∈ s.acknowledged)) :
    let s' := s.rejectSubscribe f id false
    settleSubscribe s f id minQos grant hs nl wa sa ia ui = some (false, s') ∧
    s'.issuedSubscribe.lookup f = none ∧
    s'.acknowledged = s.acknowledged ∧ s'.downgraded = s.downgraded ∧
    (∀ x ∉ s'.uncertain, x ∈ broker ↔ x ∈ s'.acknowledged) ∧
    (∀ filters, (f ∉ s.acknowledged ∨ f ∈ s.downgraded) → f ∈ filters →
      f ∈ (s'.syncFilters filters).2.subscribe) ∧
    (∀ filters, f ∉ s.acknowledged → f ∉ s.downgraded →
      (∀ p ∈ s.issuedUnsubscribe, p.1 ≠ f) → f ∉ filters →
      f ∉ (s'.syncFilters filters).2.unsubscribe) ∧
    (∀ filters, (f ∈ s.acknowledged ∨ f ∈ s.downgraded) →
      (∀ p ∈ s.issuedUnsubscribe, p.1 ≠ f) → f ∉ filters →
      f ∈ (s'.syncFilters filters).2.unsubscribe) ∧
    (∀ filters, (f ∈ s.acknowledged ∨ f ∈ s.downgraded) → f ∉ filters →
      f ∈ (reconnect (s'.disconnect.syncFilters filters).1 true).2.unsubscribe) := by
  have hmem : grant ∈ subackRefusals := by
    simpa using refused
  have hgt2 : ¬ grant ≤ 2 := by
    simp only [subackRefusals, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hfail : grantFilter s f id minQos grant hs nl wa sa ia ui = none := by
    simp [grantFilter, guard, hgt2]
  let s' := s.rejectSubscribe f id false
  have ⟨hnone, hunsub, _, hneg⟩ := rejectSubscribe_clears_issued s f id false live hit
  obtain ⟨hack, hdown⟩ := hneg rfl
  have hnone' : s'.issuedSubscribe.lookup f = none := hnone
  have hack' : s'.acknowledged = s.acknowledged := hack
  have hdown' : s'.downgraded = s.downgraded := hdown
  have hlive' : s'.connected = true := by
    simp [s', Session.rejectSubscribe, live, hit]
  refine ⟨by simp [settleSubscribe, guard, live, hit, hmem, hgt2, hfail],
    hnone, hack, hdown, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [hack']
    by_cases hxf : x = f
    · subst hxf
      rcases hF with hfd | hbk
      · exfalso
        apply hx
        exact List.mem_append_right _ (hdown'.symm ▸ hfd)
      · exact hbk
    · have hxOld : x ∉ s.uncertain := by
        intro hmem
        apply hx
        simp only [Session.uncertain, Session.rejectSubscribe, live, hit, beq_self_eq_true,
          Bool.and_self, ↓reduceIte, Bool.false_eq_true, List.map_append, List.mem_append,
          List.mem_map, List.mem_filter, bne_iff_ne, Prod.exists] at hmem ⊢
        rcases hmem with (⟨a, b, hab, rfl⟩ | ⟨a, b, hab, rfl⟩) | hdm
        · exact Or.inl (Or.inl ⟨a, b, ⟨hab, hxf⟩, rfl⟩)
        · exact Or.inl (Or.inr ⟨a, b, hab, rfl⟩)
        · exact Or.inr hdm
      exact known x hxOld
  · intro filters hwant hmem
    rw [syncFilters_connected_actions s' filters hlive']
    rcases hwant with hna | hd
    · have hna' : f ∉ s'.acknowledged := hack'.symm ▸ hna
      simp [Session.pendingSubscribe, Session.required, reconcileFilters, List.mem_eraseDups,
        hmem, hna', hnone']
    · have hd' : f ∈ s'.downgraded := hdown'.symm ▸ hd
      have hunc' : f ∈ ({ s' with active := filters.eraseDups } : Session).uncertain :=
        List.mem_append_right _ hd'
      simp [Session.pendingSubscribe, Session.required, reconcileFilters, List.mem_eraseDups,
        hmem, hunc', hnone']
  · intro filters hna hnd noUnsub hnotMem
    rw [syncFilters_connected_actions s' filters hlive']
    have hna' : f ∉ s'.acknowledged := hack'.symm ▸ hna
    have hnotUnc : f ∉ ({ s' with active := filters.eraseDups } : Session).uncertain := by
      simp only [Session.uncertain, s', Session.rejectSubscribe, live, hit, beq_self_eq_true,
        Bool.and_self, ↓reduceIte, Bool.false_eq_true, List.map_append, List.mem_append,
        List.mem_map, List.mem_filter, bne_iff_ne, Prod.exists, not_or]
      refine ⟨⟨?_, ?_⟩, hnd⟩
      · rintro ⟨a, b, ⟨_, hne⟩, rfl⟩; exact hne rfl
      · rintro ⟨a, b, hmem, rfl⟩; exact noUnsub (a, b) hmem rfl
    simp [Session.pendingUnsubscribe, Session.required, reconcileFilters, List.mem_eraseDups,
      hnotMem, hna', hnotUnc]
  · intro filters hkeep noUnsub hnotMem
    rw [syncFilters_connected_actions s' filters hlive']
    have hunsubNone : s'.issuedUnsubscribe.lookup f = none := by
      rw [show s'.issuedUnsubscribe = s.issuedUnsubscribe from hunsub]
      exact lookup_eq_none_of_forall_ne s.issuedUnsubscribe f noUnsub
    rcases hkeep with ha | hd
    · have ha' : f ∈ s'.acknowledged := hack'.symm ▸ ha
      simp [Session.pendingUnsubscribe, Session.required, reconcileFilters, List.mem_eraseDups,
        hnotMem, ha', hunsubNone]
    · have hd' : f ∈ s'.downgraded := hdown'.symm ▸ hd
      have hunc' : f ∈ ({ s' with active := filters.eraseDups } : Session).uncertain :=
        List.mem_append_right _ hd'
      simp [Session.pendingUnsubscribe, Session.required, reconcileFilters, List.mem_eraseDups,
        hnotMem, hunc', hunsubNone]
  · intro filters hkeep hnotMem
    have hrec := (reconnect_session_present_mem (s'.disconnect.syncFilters filters).1 f).2
    rw [hrec]
    have hact : (s'.disconnect.syncFilters filters).1.active = filters.eraseDups := rfl
    have hackOff : (s'.disconnect.syncFilters filters).1.acknowledged = s'.acknowledged := rfl
    have huncOff : (s'.disconnect.syncFilters filters).1.uncertain = s'.uncertain := rfl
    rcases hkeep with ha | hd
    · have ha' : f ∈ s'.acknowledged := hack'.symm ▸ ha
      simp [hact, hackOff, List.mem_eraseDups, hnotMem, ha']
    · have hd' : f ∈ s'.downgraded := hdown'.symm ▸ hd
      have hunc' : f ∈ s'.uncertain := List.mem_append_right _ hd'
      simp [hact, huncOff, List.mem_eraseDups, hnotMem, hunc']

/-- Without Session Present, `recoverSession` returns all prior pending attempts as uncertain,
replays none, quarantines every dropped attempt through `now + delay` inclusive (blocking
non-zero QoS `startPublish` reuse), and retains still-active prior quarantines. -/
theorem recoverSession_absent_quarantines_uncertain (c d : Connection) (w s : Bool)
    (lostAt now delay : Nat) (replay uncertain : List Attempt) (acts : SubscriptionActions)
    (ok : recoverSession c false w s lostAt now delay = some (d, replay, uncertain, acts)) :
    replay = [] ∧ uncertain = c.pending ∧
    (∀ a ∈ uncertain, ∀ qos t cap, qos ≠ 0 → t ≤ now + delay →
      startPublish d qos a.packet t cap = none) ∧
    (∀ q ∈ c.quarantine, now ≤ q.2 → q ∈ d.quarantine) := by
  simp [recoverSession, guard] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  simp at ok
  obtain ⟨rfl, rfl, rfl, _⟩ := ok
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro a ha qos t cap hqos ht
    have hqmem : (a.packet, now + delay) ∈
        (c.pending.map fun a => (a.packet, now + delay)) ++
          c.quarantine.filter (fun x => decide (now ≤ x.2)) :=
      List.mem_append_left _ (List.mem_map.mpr ⟨a, ha, rfl⟩)
    have hany :
        ((c.pending.map fun a => (a.packet, now + delay)) ++
          c.quarantine.filter (fun x => decide (now ≤ x.2))).any
          (fun x => x.1 == a.packet && decide (t ≤ x.2)) = true :=
      List.any_eq_true.mpr ⟨(a.packet, now + delay), hqmem, by simp [ht]⟩
    simp [startPublish, guard, hqos, hany]
  · intro q hq hle
    exact List.mem_append_right _ (List.mem_filter.mpr ⟨hq, by simpa using hle⟩)

/-- Every active filter and every emitted `SUBSCRIBE`/`UNSUBSCRIBE` filter from
`recoverSession` satisfies the broker's negotiated wildcard and shared capabilities. -/
theorem recoverSession_capability_bounds (c d : Connection) (present wild shared : Bool)
    (lostAt now delay : Nat) (replay uncertain : List Attempt) (acts : SubscriptionActions)
    (ok : recoverSession c present wild shared lostAt now delay =
      some (d, replay, uncertain, acts))
    (f : String) (hf : f ∈ c.session.active ∨ f ∈ acts.subscribe ∨ f ∈ acts.unsubscribe) :
    (wild = true ∨ (f.contains '#' = false ∧ f.contains '+' = false)) ∧
    (shared = true ∨ f.startsWith "$share/" = false) := by
  simp [recoverSession, guard] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok
  · rename_i hcap
    simp at ok
    obtain ⟨_, _, _, rfl⟩ := ok
    rcases hf with ha | hs | hu
    · simpa using hcap.1 f ha
    · simpa using hcap.2.1 f hs
    · simpa using hcap.2.2 f hu
  · contradiction

-- Regression guards for positive-downgraded vs negative SUBACK settlement, invalid SUBACK
-- reason codes, absent-session quarantine symmetry, and recoverSession wildcard/shared
-- unsubscribe capability enforcement (for both acknowledged and downgraded filters).
#guard Id.run do
  let base : Service := { config := { mapping := .mqttLocal, hostName := some "device1" } }
  let live : Session := { cleanStart := false, sessionExpiry := 60, connected := true }
  let (.ok, svc) := register base registration | return false
  let some (s, add) := live.syncFromService svc | return false
  let [f] := add.subscribe | return false
  let (.done .ok, gone) := startUnregister svc registration none | return false
  let checkDowngrade (minQos grant : Nat) : Bool := Id.run do
    let some (false, low) :=
        settleSubscribe s f s.lastIssue minQos grant false false true true false false
      | return false
    let (retryS, retryA) := low.syncFilters [f]
    let some (true, healed) :=
        settleSubscribe retryS f retryS.lastIssue minQos minQos false false true true false false
      | return false
    let some (offOnline, dropOnline) := low.syncFromService gone | return false
    let unsubDone := offOnline.ackUnsubscribe f offOnline.lastIssue
    let some (offOnly, offActs) := low.disconnect.syncFromService gone | return false
    let (resumed, dropResume) := reconnect offOnly true
    return low.acknowledged.isEmpty && low.issuedSubscribe.isEmpty &&
      low.downgraded == [f] && low.uncertain == [f] &&
      retryA == { subscribe := [f], unsubscribe := [] } &&
      healed.acknowledged == [f] && healed.downgraded.isEmpty && healed.uncertain.isEmpty &&
      offOnline.active.isEmpty && dropOnline == { subscribe := [], unsubscribe := [f] } &&
      unsubDone.acknowledged.isEmpty && unsubDone.downgraded.isEmpty &&
      unsubDone.uncertain.isEmpty && offActs == {} &&
      resumed.active.isEmpty && dropResume == { subscribe := [], unsubscribe := [f] }
  let some (_, dropPending) := s.syncFromService gone | return false
  let some (offPending, _) := s.disconnect.syncFromService gone | return false
  return f == "device1/3BA/1/3/9876" && checkDowngrade 1 0 && checkDowngrade 2 1 &&
    dropPending.unsubscribe == [f] && (reconnect offPending true).2.unsubscribe == [f]

#guard Id.run do
  let s0 : Session := (reconnect { cleanStart := false, sessionExpiry := 20 } false).1
  let (s1, _) := s0.syncFilters ["up/a"]
  let expected : List Nat :=
    [0, 1, 2, 0x80, 0x83, 0x87, 0x8F, 0x91, 0x97, 0x9E, 0xA1, 0xA2]
  let accepted := (List.range 256).filter fun code =>
    (settleSubscribe s1 "up/a" 1 1 code false false true true false false).isSome
  let rejected := (List.range 256).filter fun code =>
    (settleSubscribe s1 "up/a" 1 1 code false false true true false false).isNone
  return accepted == expected && accepted.length == 12 && rejected.length == 244

#guard Id.run do
  let s0 : Session := (reconnect { cleanStart := false, sessionExpiry := 20 } false).1
  let (s1, sub1) := s0.syncFilters ["up/a"]
  -- Fresh negative SUBACK (0x80): retries while wanted, zero spurious UNSUBSCRIBE on removal.
  let some (false, sNeg) := settleSubscribe s1 "up/a" 1 1 0x80 false false true true false false
    | return false
  -- Invalid MQTT 5.0 SUBACK reason codes outside 0x00..0x02 and subackRefusals return none
  -- (0x00..0xFF is swept exhaustively above; check out-of-byte boundary 0x100 here too).
  let invalidRejected :=
    (settleSubscribe s1 "up/a" 1 1 3 false false true true false false).isNone &&
    (settleSubscribe s1 "up/a" 1 1 0x7F false false true true false false).isNone &&
    (settleSubscribe s1 "up/a" 1 1 0x100 false false true true false false).isNone
  -- Downgraded filter + failed 0x87 retry (online and after Session Present = true reconnect).
  let some (false, sLow) := settleSubscribe s1 "up/a" 1 1 0 false false true true false false
    | return false
  let (sLowRetry, _) := sLow.syncFilters ["up/a"]
  let some (false, sLowNeg) :=
      settleSubscribe sLowRetry "up/a" sLowRetry.lastIssue 1 0x87 false false true true false false
    | return false
  let (sLowRec, _) := reconnect sLow.disconnect true
  let some (false, sLowRecNeg) :=
      settleSubscribe sLowRec "up/a" sLowRec.lastIssue 1 0x87 false false true true false false
    | return false
  -- Previously acknowledged filter + lost UNSUBSCRIBE + Session Present = true + 0x87 refusal.
  let sAck := s1.ackSubscribe "up/a" 1
  let (sUn, _) := sAck.syncFilters []
  let (sOff, _) := sUn.disconnect.syncFilters ["up/a"]
  let (sRec, recActs) := reconnect sOff true
  let some (false, sRej) :=
      settleSubscribe sRec "up/a" sRec.lastIssue 1 0x87 false false true true false false
    | return false
  -- Online reversal (acknowledged -> UNSUBSCRIBE -> superseded SUBSCRIBE -> 0x87 refusal).
  let (sRev, _) := sUn.syncFilters ["up/a"]
  let some (false, sRevNeg) :=
      settleSubscribe sRev "up/a" sRev.lastIssue 1 0x87 false false true true false false
    | return false
  -- Lost SUBACK + Session Present = true reconnect + 0x87 refusal preserves cleanup obligation.
  let (sLostRec, _) := reconnect s1.disconnect true
  let some (false, sLostNeg) :=
      settleSubscribe sLostRec "up/a" sLostRec.lastIssue 1 0x87 false false true true false false
    | return false
  return sub1.subscribe == ["up/a"] && invalidRejected &&
    sNeg.issuedSubscribe.isEmpty && sNeg.acknowledged.isEmpty &&
    sNeg.downgraded.isEmpty && sNeg.uncertain.isEmpty &&
    (sNeg.syncFilters ["up/a"]).2 == { subscribe := ["up/a"], unsubscribe := [] } &&
    (sNeg.syncFilters []).2 == { subscribe := [], unsubscribe := [] } &&
    (settleSubscribe sNeg "up/a" 1 1 1 false false true true false false).isNone &&
    sLowNeg.downgraded == ["up/a"] && sLowNeg.acknowledged.isEmpty &&
    (sLowNeg.syncFilters ["up/a"]).2 == { subscribe := ["up/a"], unsubscribe := [] } &&
    (sLowNeg.syncFilters []).2 == { subscribe := [], unsubscribe := ["up/a"] } &&
    sLowRecNeg.downgraded == ["up/a"] &&
    (sLowRecNeg.syncFilters []).2 == { subscribe := [], unsubscribe := ["up/a"] } &&
    recActs == { subscribe := ["up/a"], unsubscribe := [] } &&
    sRej.acknowledged == ["up/a"] && sRej.downgraded == ["up/a"] &&
    sRej.issuedSubscribe.isEmpty &&
    (sRej.syncFilters ["up/a"]).2 == { subscribe := ["up/a"], unsubscribe := [] } &&
    (sRej.syncFilters []).2 == { subscribe := [], unsubscribe := ["up/a"] } &&
    (reconnect (sRej.disconnect.syncFilters []).1 true).2 ==
      { subscribe := [], unsubscribe := ["up/a"] } &&
    sRevNeg.downgraded == ["up/a"] &&
    (sRevNeg.syncFilters ["up/a"]).2 == { subscribe := ["up/a"], unsubscribe := [] } &&
    (sRevNeg.syncFilters []).2 == { subscribe := [], unsubscribe := ["up/a"] } &&
    sLostNeg.downgraded == ["up/a"] &&
    (sLostNeg.syncFilters ["up/a"]).2 == { subscribe := ["up/a"], unsubscribe := [] } &&
    (sLostNeg.syncFilters []).2 == { subscribe := [], unsubscribe := ["up/a"] }

#guard
  let c0 : Connection :=
    { session := { cleanStart := false, sessionExpiry := 20, connected := true },
      epoch := 1, pending := [], quarantine := [], received := [],
      pingDue := some 5, closing := false, callbacks := 0 }
  match startPublish c0 1 1 0 2 with
  | some c1 =>
    match startPublish c1 1 2 0 2 with
    | some c2 =>
      match settlePublish c2 1 1 4 0 0 10 with
      | some (_, c3) =>
        let cOff := { c3 with session := c3.session.disconnect }
        match recoverSession cOff false true true 0 0 10 with
        | some (cRec, replay, uncertain, _) =>
          replay == [] && uncertain == [⟨1, 2, .puback⟩] &&
          (startPublish cRec 1 1 0 2).isNone &&
          (startPublish cRec 1 2 0 2).isNone &&
          (startPublish cRec 1 2 10 2).isNone &&
          (startPublish cRec 1 2 11 2).isSome
        | none => false
      | none => false
    | none => false
  | none => false

#guard Id.run do
  let s0 : Session := { cleanStart := false, sessionExpiry := 20, connected := true }
  let (sw1, _) := s0.syncFilters ["up/+"]
  let sw2 := (sw1.ackSubscribe "up/+" 1).disconnect
  let (sw3, _) := sw2.syncFilters []
  let (ss1, _) := s0.syncFilters ["$share/g/up/a"]
  let ss2 := (ss1.ackSubscribe "$share/g/up/a" 1).disconnect
  let (ss3, _) := ss2.syncFilters []
  let some (false, swLow) :=
      settleSubscribe sw1 "up/+" 1 1 0 false false true true false false
    | return false
  let some (false, ssLow) :=
      settleSubscribe ss1 "$share/g/up/a" 1 1 0 true false true true false false
    | return false
  let (swLowOff, _) := swLow.disconnect.syncFilters []
  let (ssLowOff, _) := ssLow.disconnect.syncFilters []
  let cW : Connection := { connection with session := sw3 }
  let cS : Connection := { connection with session := ss3 }
  let cWLow : Connection := { connection with session := swLowOff }
  let cSLow : Connection := { connection with session := ssLowOff }
  return (recoverSession cW true false true 0 0).isNone &&
    (recoverSession cS true true false 0 0).isNone &&
    (recoverSession cW true true true 0 0).isSome &&
    (recoverSession cS true true true 0 0).isSome &&
    (recoverSession cWLow true false true 0 0).isNone &&
    (recoverSession cSLow true true false 0 0).isNone &&
    ((recoverSession cWLow true true true 0 0).map (·.2.2.2.unsubscribe) == some ["up/+"]) &&
    ((recoverSession cSLow true true true 0 0).map (·.2.2.2.unsubscribe) == some ["$share/g/up/a"])

end UPProtocol.Transport.Classic.Broker
