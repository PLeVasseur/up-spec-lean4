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

/-- MQTT property 4 encodes exactly the supplied sink. -/
theorem sink_property (m : Message) :
    (properties m).lookup "4" = m.sink.map Uri.render := by
  cases h : m.sink with
  | some u => simp [properties, property, h]; rfl
  | none =>
    simp [properties, property, h]
    rintro a b (⟨_, rfl⟩|⟨_, rfl⟩|⟨_, rfl⟩|⟨_, rfl⟩|⟨_, rfl⟩|⟨_, rfl⟩) <;> decide

private theorem varIntSize_mono {a b : Nat} (h : a ≤ b) : varIntSize a ≤ varIntSize b := by
  unfold varIntSize
  repeat' split
  all_goals omega

private theorem mqttPropertyBytes_base_le (m : Message) (hasPfi : Bool) :
    mqttPropertyBytes m false ≤ mqttPropertyBytes m hasPfi := by
  cases hasPfi <;> simp [mqttPropertyBytes]

private theorem mqttRemainingLength_base_le (name : String) (remote : Bool) (m : Message)
    (qos : Nat) (hasPfi : Bool) :
    mqttRemainingLength name remote m 0 false ≤ mqttRemainingLength name remote m qos hasPfi := by
  unfold mqttRemainingLength
  have hp := mqttPropertyBytes_base_le m hasPfi
  have hv := varIntSize_mono hp
  split <;> simp <;> omega

private theorem mqttWireOk_implies_base (name : String) (remote : Bool) (m : Message)
    (qos : Nat) (hasPfi : Bool) (h : mqttWireOk name remote m qos hasPfi = true) :
    mqttWireOk name remote m 0 false = true := by
  simp only [mqttWireOk, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  refine ⟨⟨⟨⟨⟨by decide, h.1.1.1.1.2⟩, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, ?_⟩
  exact Nat.le_trans (mqttRemainingLength_base_le name remote m qos hasPfi) h.2

private theorem mqttDomain_implies_base (name : String) (remote : Bool) (m : Message)
    (qos : Nat) (hasPfi : Bool) (h : mqttDomain name remote m qos hasPfi = true) :
    mqttDomain name remote m 0 false = true := by
  simp only [mqttDomain, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, mqttWireOk_implies_base name remote m qos hasPfi h.2⟩

private theorem mqttWireOk_false_of_base (name : String) (remote : Bool) (m : Message)
    (qos : Nat) (hasPfi : Bool) (h : mqttWireOk name remote m 0 false = false) :
    mqttWireOk name remote m qos hasPfi = false := by
  cases hq : mqttWireOk name remote m qos hasPfi with
  | false => rfl
  | true =>
    have hb := mqttWireOk_implies_base name remote m qos hasPfi hq
    simp [h] at hb

private theorem mqttDomain_false_of_base (name : String) (remote : Bool) (m : Message)
    (qos : Nat) (hasPfi : Bool) (h : mqttDomain name remote m 0 false = false) :
    mqttDomain name remote m qos hasPfi = false := by
  cases hq : mqttDomain name remote m qos hasPfi with
  | false => rfl
  | true =>
    have hb := mqttDomain_implies_base name remote m qos hasPfi hq
    simp [h] at hb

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
        have hd : mqttDomain c.emissionName false m c.mqttQos c.mqttHasPfi = true := by
          simpa [image] using h
        exact mqttDomain_implies_base c.emissionName false m c.mqttQos c.mqttHasPfi hd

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
        have hdq : mqttDomain c.emissionName true m c.mqttQos c.mqttHasPfi = true := by
          simpa [image] using h
        have hd := mqttDomain_implies_base c.emissionName true m c.mqttQos c.mqttHasPfi hdq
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
  have badq := mqttDomain_false_of_base c.emissionName false m c.mqttQos c.mqttHasPfi bad
  constructor
  · simp [gate, ok, local_, image, badq]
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
  have hdomq := mqttDomain_false_of_base c.emissionName remote m c.mqttQos c.mqttHasPfi hdom
  have hImg : image c.mapping m c.emissionName c.mqttQos c.mqttHasPfi = false := by
    cases remote <;> simp [hmap, image, hdomq]
  constructor
  · unfold gate
    simp [ok, noEarly, hImg]
  · simp [mqtt, ok, hdom]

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
  exact ⟨hd.2.1.1.1.1.2, hd.2.1.1.1.2, hd.2.2⟩

/-- A valid message violating a fixed MQTT 5 wire limit (for example a `token` containing
`U+0000` or longer than `65,535` bytes) lies outside the intrinsic domain: the gate refuses it at
step 3 with the domain refusal (`OutOfRange`) and the mapping constructs no packet. -/
theorem mqtt_wire_limits_out_of_range (c : Config) (m : Message) (ok : m.valid)
    (local_ : c.mapping = .mqttLocal) (bad : mqttWireOk c.emissionName false m = false) :
    gate c m = some .domain ∧ mqtt c.emissionName false m = .error .outOfRange := by
  have badq := mqttWireOk_false_of_base c.emissionName false m c.mqttQos c.mqttHasPfi bad
  have hd : mqttDomain c.emissionName false m = false := by simp [mqttDomain, bad]
  have hdq : mqttDomain c.emissionName false m c.mqttQos c.mqttHasPfi = false := by
    simp [mqttDomain, badq]
  exact ⟨by simp [gate, ok, local_, image, hdq], by simp [mqtt, ok, hd]⟩

/-- After validation, any earlier contractual check, intrinsic MQTT domain checks and sender
authorization pass, a message whose total encoded packet size (`mqttPacketSize` at the configured
`mqttQos` and `mqttHasPfi`) exceeds the broker-negotiated `maxPacketBytes` ceiling fails at
Classic step 4 with `.negotiated` (`ResourceExhausted`), independently of payload `maxBytes`
(`dsn~up-transport-mqtt5-attributes-mapping~6`, `dsn~utransport-send-refusal-order~1`). -/
theorem mqtt_packet_limit_step4 (c : Config) (remote : Bool) (m : Message) (lim : Nat)
    (ok : m.valid)
    (hmap : c.mapping = if remote then .mqttRemote else .mqttLocal)
    (noEarly : (c.mapping == .mqttRemote && c.rejectMissingRemoteSink && m.sink.isNone) = false)
    (inDom : mqttDomain c.emissionName remote m c.mqttQos c.mqttHasPfi = true)
    (authOk : c.senders.any
      (fun names => !names.contains (resolveAuthority c m.source.authority)) = false)
    (hlim : c.maxPacketBytes = some lim)
    (over : mqttPacketSize c.emissionName remote m c.mqttQos c.mqttHasPfi > lim) :
    gate c m = some .negotiated := by
  have hImg : image c.mapping m c.emissionName c.mqttQos c.mqttHasPfi = true := by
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
  have badq := mqttWireOk_false_of_base c.emissionName remote m c.mqttQos c.mqttHasPfi badWire
  have hdom : mqttDomain c.emissionName remote m c.mqttQos c.mqttHasPfi = false := by
    simp [mqttDomain, badq]
  have hImg : image c.mapping m c.emissionName c.mqttQos c.mqttHasPfi = false := by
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
  | zenoh =>
    simp only [hostNameOkFor, zenohHostOk, Bool.and_eq_true] at ok
    exact ok.1
  | iceoryx =>
    simpa [hostNameOkFor] using ok

/-- Setup with a segmented mapping supplies a binding-checked emission host (`hostNameOkFor`). -/
theorem configured_host_checked (c d : Config) (ok : configure c = some d)
    (seg : d.mapping.segmented = true) : hostNameOkFor d.mapping d.emissionName = true := by
  simp only [configure, Option.guard] at ok
  split at ok
  · rename_i h
    cases ok
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    rcases h.1.2 with h2 | h2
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
  have hzforb : "[v1.a+b]".toList.any zenohForbidden = false := by decide
  have hmqtt : mqttHostOk "[v1.a+b]" = false := by
    simp only [mqttHostOk, hok, hforb, Bool.not_true, Bool.and_false, Bool.false_and]
  have hzen : zenohHostOk "[v1.a+b]" = true := by
    simp only [zenohHostOk, hok, hzforb, Bool.not_false, Bool.and_true]
  simp [configure, Mapping.segmented, hostNameOkFor, hok, hmqtt, hzen, Option.guard,
    Option.isSome, Option.isNone, Option.any]

/-- Any authority containing a Zenoh key-expression operator (`/*$?#{}` — including IPvFuture
literals carrying `$` or `*`) is rejected consistently by `hostNameOkFor .zenoh`, `configure`,
and `Broker.zenohHostOk`. -/
theorem zenoh_operator_authority_rejected (s : String) (hforb : s.toList.any zenohForbidden = true) :
    zenohHostOk s = false ∧ hostNameOkFor .zenoh s = false ∧
      Broker.zenohHostOk s = false ∧
      configure { mapping := .zenoh, hostName := some s } = none := by
  have hz : zenohHostOk s = false := by simp [zenohHostOk, hforb]
  refine ⟨hz, hz, hz, ?_⟩
  simp [configure, Mapping.segmented, hostNameOkFor, Option.guard, hz]

/-- The optional omitted-sink matching name never influences admission or emission: the gate
only reads the separate emission host. -/
theorem gate_ignores_local_name (c : Config) (x : Option String) (m : Message) :
    gate { c with localName := x } m = gate c m := by
  simp [gate, Config.emissionName, exceedsMqttPacketLimit, resolveAuthority]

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
  simp [zenohHostOk, Classic.zenohHostOk] at h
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
private def packet : Packet :=
  ⟨topic "" publication,properties publication,none,none,none,[]⟩

/-- MQTT QoS cannot exceed two even under unlimited negotiated packet sizes. -/
theorem unsupported_qos (p : Packet) (q : Nat) (id f : Option Nat) (n b : Nat) (bad : 2 < q) :
    packetExtent p q id f n b = none := by
  simp [packetExtent, guard, Nat.not_le.mpr bad]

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

/-- For every packet emitted by `Classic.mqtt`, `Broker.packetExtent` measures the exact same
total encoded byte count as `Classic.mqttPacketSize` at `(qos, pfi.isSome)` — accounting for
both QoS 1/2 Packet Identifiers (`+2` bytes) and Payload Format Indicator (`+2` property bytes). -/
theorem packetExtent_eq_mqttPacketSize (name : String) (remote : Bool) (m : Message)
    (p : Packet) (qos : Nat) (pid pfi : Option Nat) (limit backing n : Nat)
    (hEmit : mqtt name remote m = .ok p)
    (hExt : packetExtent p qos pid pfi limit backing = some n) :
    n = mqttPacketSize name remote m qos pfi.isSome := by
  have extract (ok1 ok2 : Bool) (sz : Nat)
      (h : (do guard ok1; guard ok2; return sz : Option Nat) = some n) : n = sz := by
    by_cases h1 : ok1
    · simp [guard, h1] at h
      split at h
      · cases h; rfl
      · contradiction
    · simp [guard, h1] at h
      contradiction
  unfold mqtt at hEmit
  split at hEmit; · cases hEmit
  split at hEmit; · cases hEmit
  cases hEmit
  unfold packetExtent at hExt
  have hsz := extract _ _ _ hExt
  simpa [mqttPacketSize, mqttRemainingLength, mqttPropertyBytes,
    Option.isSome_map, Option.map_map, Function.comp_def] using hsz

/-- Whenever `Classic.mqttPacketSize` at `(qos, pfi.isSome)` exceeds `limit`, `Broker.packetExtent`
also rejects the emitted packet (`none`), closing the QoS 1/2 + PFI size gap between
`Classic.gate` and `Broker.prepareWrite`. -/
theorem packetExtent_none_of_gt_mqttPacketSize (name : String) (remote : Bool) (m : Message)
    (p : Packet) (qos : Nat) (pid pfi : Option Nat) (limit backing : Nat)
    (hEmit : mqtt name remote m = .ok p)
    (over : mqttPacketSize name remote m qos pfi.isSome > limit) :
    packetExtent p qos pid pfi limit backing = none := by
  cases h : packetExtent p qos pid pfi limit backing with
  | none => rfl
  | some n =>
    have heq := packetExtent_eq_mqttPacketSize name remote m p qos pid pfi limit backing n hEmit h
    have hb := (measured_bounds p qos pid pfi limit backing n h).1
    omega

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

end UPProtocol.Transport.Classic.Broker
