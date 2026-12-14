import UPProtocol.Spec.Transport.Bindings

/-!
# Classic validation, listeners and binding ambiguities

## Main definitions

* `Id.valid`, `Uri.render`, `hintUri`, `Message.valid`, `validate`, `providerReply`.
* `gate`, `send`, `complete`, `Pattern.valid`, `register`, `scan`, `dispatch`, `unregister`.
* `serviceName`, `iceCompatible`, `zenoh`, `cloud`, `mqtt`, `restoreTtl`, `restoreBody`.

## Main theorems

* `validated_body`, `ttl_tie`, `past_ttl`, `canonical_status_round_trip`,
  `raw_status_representable`.
* `validation_first`, `handover_exact`, `first_match`, `unregister_cancels`, `no_start_after`.
* `canonical_ttl`, `mqtt_strings`, `empty_string_preserved`, `mqtt_string_three_way_round_trip`,
  `sink_property`, `remote_sinkless_out_of_range`, `remote_local_sink_out_of_range`.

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
  * `dsn~utransport-unregisterlistener-no-self-wait~1`
* `up-l1/bindings/mqtt_5.adoc`
  * `dsn~up-transport-mqtt5-attributes-mapping~5`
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

/-- Every canonical `UCode` round-trips through its signed 32-bit wire status integer
-/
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
      mqtt (c.localName.getD "") true m = .error .outOfRange := by
  simp [gate, mqtt, image, mqttDomain, mqttRemoteEligible, ok, remote, noContract, missing]

/-- A valid directed message with an empty original `sink.authority` lies outside
the D2D intrinsic domain and fails with `.domain` (`OutOfRange`) without local substitution. -/
theorem remote_local_sink_out_of_range (c : Config) (m : Message) (u : Uri) (ok : m.valid)
    (remote : c.mapping = .mqttRemote) (hs : m.sink = some u) (emptyAuth : u.authority = "") :
    gate c m = some .domain ∧
      mqtt (c.localName.getD "") true m = .error .outOfRange := by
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

/-- A running call of an earlier generation never blocks completion, and neither does
the calling invocation itself. -/
theorem other_generations_free (s : Service) (k : Registration) (caller : Option Nat)
    (push : s.config.push) (ok : k.pattern.valid) (listed : k ∈ s.listeners)
    (free : ∀ i ∈ s.running, i.key = k → some i.generation = generation s k →
      some i.number = caller) :
    (unregister s k caller).1 = some .ok := by
  have lc : s.listeners.contains k = true := by simpa using listed
  simp only [unregister, push, ok, lc]
  have : (s.running.any fun i =>
      (i.key == k && some i.generation == generation s k) && some i.number != caller) = false := by
    rw [List.any_eq_false]
    intro i mem
    have := free i mem
    by_cases hk : i.key = k <;> by_cases hg : some i.generation = generation s k <;> simp_all
  simp [this]

/-- A running call of the current generation, other than the caller, delays completion. -/
theorem concurrent_waits (s : Service) (k : Registration) (caller : Option Nat)
    (push : s.config.push) (ok : k.pattern.valid) (listed : k ∈ s.listeners) (i : Invocation)
    (run : i ∈ s.running) (key : i.key = k) (gen : some i.generation = generation s k)
    (other : some i.number ≠ caller) : (unregister s k caller).1 = none := by
  have : (s.running.any fun i =>
      (i.key == k && some i.generation == generation s k) && some i.number != caller) = true :=
    List.any_eq_true.mpr ⟨i, run, by simp [key, gen, other]⟩
  have lc : s.listeners.contains k = true := by simpa using listed
  simp only [unregister, push, ok, lc]
  simp [this]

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
    (ok : gate c m = none) : mqttDomain (c.localName.getD "") false m := by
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
    mqttDomain (c.localName.getD "") true m = true ∧ mqttRemoteEligible m = true := by
  unfold gate at ok
  simp only [remote] at ok
  split at ok
  · cases ok
  · split at ok
    · cases ok
    · split at ok
      · cases ok
      · rename_i _ _ h
        have hd : mqttDomain (c.localName.getD "") true m = true := by simpa [image] using h
        refine ⟨hd, ?_⟩
        simp only [mqttDomain, Bool.and_eq_true, Bool.or_eq_true] at hd
        simpa using hd.1

/-- A valid message with a forbidden character in any emitted authority (for example
the IPvFuture literal `[v1.a+b]`, exercised in the walkthrough) is refused by the gate with the
domain refusal, after validation, and packet construction returns OutOfRange. -/
theorem forbidden_authority_refused (c : Config) (m : Message) (ok : m.valid)
    (local_ : c.mapping = .mqttLocal) (bad : mqttDomain (c.localName.getD "") false m = false) :
    gate c m = some .domain ∧ (match mqtt (c.localName.getD "") false m with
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

end Classic
end UPProtocol.Transport
