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
  `canonical_status_round_trip`, `raw_status_representable`.
* `validation_first`, `handover_exact`, `first_match`, `unregister_cancels`, `no_start_after`.
* `canonical_ttl`, `mqtt_strings`, `empty_string_preserved`, `mqtt_string_three_way_round_trip`,
  `sink_property`, `remote_sinkless_out_of_range`, `remote_local_sink_out_of_range`.
* `other_generations_free`, `concurrent_waits`, `outside_waits_for_marked`, `self_unregister_marks`,
  `mutual_self_unregister_completes` (`dsn~utransport-unregisterlistener-no-self-wait~2`).
* `mqtt_packet_wire_ok`, `mqtt_wire_limits_out_of_range` (MQTT 5 fixed wire limits).
* `configured_host_nonempty`, `emitted_segment_nonempty`, `checked_segments_nonempty`,
  `gate_ignores_local_name`, `missing_host_refused` (checked emission host resolver).
* `cloud_round_trip`, `mqtt_round_trip` (receive inverses under `TextParser`).

## up-spec References

* `basics/uattributes.adoc`
  * `def~umessage-send-validation-set~2`
* `basics/uri.adoc`
  * `dsn~uri-path-mapping~4`
* `up-l1/utransport.adoc`
  * `dsn~utransport-send-refusal-order~1`
  * `dsn~utransport-send-handed-over~1`
  * `dsn~utransport-receive-least-recent~1`
  * `dsn~utransport-registerlistener-idempotent~2`
  * `dsn~utransport-unregisterlistener-no-self-wait~2`
  * `dsn~utransport-unregisterlistener-completes-after-inflight~2`
* `up-l1/bindings/mqtt_5.adoc`
  * `dsn~up-transport-mqtt5-attributes-mapping~6`
  * `dsn~up-transport-mqtt5-ttl-receiver-expiry~1`
* `up-l1/bindings/zenoh.adoc`
  * `dsn~up-transport-zenoh-key-expr~2`
* `up-l1/bindings/cloudevents.adoc`
  * `dsn~ce-ttl-plevel-sender-range~1`
  * `dsn~ce-ttl-plevel-receiver-negative~1`
  * `dsn~cloudevents-uattributes-mapping-table~2`
* `up-l1/bindings/iceoryx2.adoc`
  * `dsn~up-transport-iceoryx2-service-name~2`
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

/-- Out-of-domain raw numeric priorities (such as `8` or `-1`) and unrecognized raw kinds
are rejected before a typed transport `Message` can be constructed. -/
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
    unregister s k caller = (some .invalidArgument,s) := by simp [unregister,push,bad]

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
    unregister s k caller = (some .notFound,s) := by simp [unregister,push,ok,unknown]

/-- Unregistration cancels every queued invocation of the ending generation, whether
or not completion must still wait. -/
theorem unregister_cancels (s : Service) (k : Registration) (caller : Option Nat)
    (push : s.config.push) (ok : k.pattern.valid) (listed : k ∈ s.listeners) (i : Invocation)
    (queued : i ∈ (unregister s k caller).2.owed) :
    ¬ (i.key = k ∧ some i.generation = generation s k) := by
  unfold unregister at queued
  split at queued
  · simp_all
  · split at queued
    · simp_all
    · split at queued
      · simp_all
      · dsimp only at queued
        intro ⟨h1, h2⟩
        split at queued <;>
          · have := (List.mem_filter.mp queued).2
            simp [h1, h2] at this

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
  unfold unregister
  simp only [push, ok, lc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i hany
    obtain ⟨i, mem, hi⟩ := List.any_eq_true.mp hany
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
      Bool.not_eq_true'] at hi
    obtain ⟨⟨c, hcMem, hcK, hcG, hcN⟩, hSelfOrMark⟩ := free i mem hi.1.1 hi.1.2
    have hIn : (s.running.any fun j =>
        (j.key == k && some j.generation == generation s k) && some j.number == caller) = true :=
      List.any_eq_true.mpr ⟨c, hcMem, by simp [hcK, hcG, hcN]⟩
    rcases hi.2 with hNotIn | ⟨hNe, hNotMark⟩
    · simp [hIn] at hNotIn
    · rcases hSelfOrMark with h | h
      · exact absurd h hNe
      · simp [h] at hNotMark
  · rfl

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
  unfold unregister
  simp only [push, ok, lc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split
  · rfl
  · rename_i hany
    rcases unexempt with hOut | ⟨hNe, hFresh⟩
    · have hInFalse : (s.running.any fun j =>
          (j.key == k && some j.generation == generation s k) &&
            some j.number == caller) = false := by
        rw [List.any_eq_false]
        intro c hc
        simp only [Bool.and_eq_true, beq_iff_eq, not_and]
        intro hkg
        exact hOut c hc hkg.1 hkg.2
      exact absurd (List.any_eq_true.mpr ⟨i, run, by simp [key, gen, hInFalse]⟩) hany
    · exact absurd (List.any_eq_true.mpr ⟨i, run, by simp [key, gen, hNe, hFresh]⟩) hany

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
  unfold unregister
  simp only [push, ok, lc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  by_cases hm : i.number ∈ s.unregistering
  · split <;> exact List.mem_append_right _ hm
  · have mem : i ∈ s.running.filter fun j =>
        (j.key == k && some j.generation == generation s k) &&
          some j.number == some i.number && !s.unregistering.contains j.number :=
      List.mem_filter.mpr ⟨run, by simp [key, gen, hm]⟩
    have memMap : i.number ∈ ((s.running.filter fun j =>
        (j.key == k && some j.generation == generation s k) &&
          some j.number == some i.number && !s.unregistering.contains j.number).map
        (·.number)).eraseDups := by
      rw [List.mem_eraseDups]
      exact List.mem_map.mpr ⟨i, mem, rfl⟩
    split <;> exact List.mem_append_left _ memMap

/-- Two running callbacks of one registration that each unregister it never wait for each
other (`dsn~utransport-unregisterlistener-no-self-wait~2`): the first call waits for the second
callback, records itself, and the second callback's call then completes with Ok. -/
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
      exact c.1.2
    · simp at h

/-- A successful unregistration removes the tuple's current generation. -/
theorem unregister_removes (s : Service) (k : Registration) (caller : Option Nat)
    (done : (unregister s k caller).1 = some .ok) :
    generation (unregister s k caller).2 k = none := by
  unfold unregister at done ⊢
  split at done
  · simp at done
  rename_i h1
  simp only [h1]
  split at done
  · simp at done
  rename_i h2
  simp only [h2]
  split at done
  · simp at done
  rename_i h3
  simp only [h3]
  dsimp only at done ⊢
  split at done
  · simp at done
  rename_i h4
  simp only [h4]
  exact lookup_removed _ _

/-- After a successful unregistration no call for that tuple starts until it is registered again:
`dispatch` requires the tuple's current generation, which unregistration removes. -/
theorem no_start_after (s : Service) (k : Registration) (caller : Option Nat) (now : Nat)
    (done : (unregister s k caller).1 = some .ok) (i : Invocation)
    (started : (dispatch (unregister s k caller).2 now).1 = some i) : i.key ≠ k := by
  intro hk
  have g := dispatch_current _ now i started
  rw [hk, unregister_removes s k caller done] at g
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

/-- A valid message with a forbidden character in any emitted authority (for example
the IPvFuture literal `[v1.a+b]`, exercised in the walkthrough) is refused by the gate with the
domain refusal, after validation, and packet construction returns OutOfRange. -/
theorem forbidden_authority_refused (c : Config) (m : Message) (ok : m.valid)
    (local_ : c.mapping = .mqttLocal) (bad : mqttDomain c.emissionName false m = false) :
    gate c m = some .domain ∧ (match mqtt c.emissionName false m with
      | .error code => some code
      | .ok _ => none) = some .outOfRange := by
  constructor
  · simp [gate, ok, local_, image, bad]
  · simp [mqtt, ok, bad]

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

/-- Setup with a segmented mapping supplies a checked, non-empty emission host. -/
theorem configured_host_nonempty (c d : Config) (ok : configure c = some d)
    (seg : d.mapping.segmented = true) : hostNameOk d.emissionName = true := by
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

/-- With a checked emission host, substitution never produces an empty authority segment. -/
theorem emitted_segment_nonempty (name : String) (u : Uri) (ok : hostNameOk name = true) :
    (if u.authority.isEmpty then name else u.authority).isEmpty = false := by
  simp only [hostNameOk, Bool.and_eq_true, Bool.not_eq_true'] at ok
  split
  · exact ok.1.1.1
  · rename_i h; simpa using h

/-- Whenever `substitutionOk p name m` holds, every emitted address of `m` under mapping `p`
produces a non-empty authority segment (and never a wildcard when `u` is non-wildcard). -/
theorem checked_segments_nonempty (p : Mapping) (name : String) (m : Message)
    (ok : substitutionOk p name m = true) :
    ∀ u ∈ substitutedAddresses p m, (emitted name u).isEmpty = false := by
  intro u hu
  have h := List.all_eq_true.mp ok u hu
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at h
  unfold emitted
  rcases h with hNonEmpty | hHost
  · simp [hNonEmpty]
  · exact emitted_segment_nonempty name u hHost

/-- The optional omitted-sink matching name never influences admission or emission: the gate
only reads the separate emission host. -/
theorem gate_ignores_local_name (c : Config) (x : Option String) (m : Message) :
    gate { c with localName := x } m = gate c m := by
  simp [gate, Config.emissionName]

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

private theorem decimal_of (P : TextParser) (n : Nat) (h : P.nat (toString n) = some n) :
    decimal P (toString n) = .ok n := by
  unfold decimal; rw [h]; simp

private theorem signed_of (P : TextParser) (n : Int) (h : P.int (toString n) = some n) :
    signed P (toString n) = .ok n := by
  unfold signed; rw [h]; simp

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
  have mEnc : p.contentType.mapM (decimal P) = .ok m.encoding := by
    rw [← hct]; exact mapM_decimal P m.encoding (fun n h => hNat n (Or.inr (Or.inr h)))
  have hTtlLt : m.ttl.getD 0 < 2^32 := by
    simp only [Message.valid, Bool.and_eq_true, decide_eq_true_eq] at valid
    exact valid.1.1.2
  have encBound : (m.encoding.any (· > 65535)) = false := by
    cases hE : m.encoding with
    | none => rfl
    | some e => simp [hE] at body ⊢; omega
  have bodyEmpty : (m.encoding.isNone && !p.body.isEmpty) = false := by
    rw [← hb]
    cases hE : m.encoding with
    | none =>
      have : m.payload = none := by
        cases hP : m.payload with
        | none => rfl
        | some _ => simp [hE, hP] at body
      simp [Message.bytes, this]
    | some _ => rfl
  have pay : (m.encoding.map fun _ => p.body) = m.payload := by
    rw [← hb]
    cases hE : m.encoding with
    | none =>
      cases hP : m.payload with
      | none => rfl
      | some _ => simp [hE, hP] at body
    | some _ =>
      cases hP : m.payload with
      | none => simp [hE, hP] at body
      | some bs => simp [Message.bytes, hP]
  simp only [unmqtt, uP, u1, u2, u3, u4, u5, u6, u7, u8, u10, u11, bind, Except.bind, pure,
    Except.pure, pId, pSrc, required, Option.bind_some, kd, pSink, pReq, pr, mPl, mEnc, encBound,
    bodyEmpty, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  have sSt : (m.status.map fun n => toString n.toInt).mapM (signed P) =
      (.ok (m.status.map Int32.toInt) : Except UCode (Option Int)) := by
    cases hS : m.status with
    | none => rfl
    | some x =>
      simp only [Option.map_some, Option.mapM_some, signed_of P _ (hInt x hS)]
      rfl
  have st : (m.status.map Int32.toInt).mapM statusOf = (.ok m.status : Except UCode _) :=
    mapM_status m.status
  simp only [sSt, st, pay]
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
-- A smaller negotiated limit stays in-domain and fails at step 4.
#guard Classic.gate { remoteConfig with maxBytes := 0 }
  { tokenRequest "" with payload := some [1], encoding := some 0 } = some .negotiated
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
