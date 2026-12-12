import UPProtocol.Spec.Transport.Bindings

/-!
# Classic validation, listeners and binding ambiguities

## Main definitions

* `Id.valid`, `Uri.render`, `hintUri`, `Message.valid`, `validate`, `providerReply`.
* `gate`, `send`, `complete`, `Pattern.valid`, `register`, `scan`, `dispatch`, `unregister`.
* `serviceName`, `iceCompatible`, `zenoh`, `cloud`, `mqtt`, `restoreTtl`, `restoreBody`.

## Main theorems

* `validated_body`, `ttl_tie`, `past_ttl`.
* `validation_first`, `handover_exact`, `first_match`, `unregister_drains`.
* `canonical_ttl`, `nonempty_round_trip`, `sink_property`.

## up-spec References

* `basics/uattributes.adoc`
  * `def~umessage-send-validation-set~1`
* `basics/uri.adoc`
  * `dsn~uri-path-mapping~4`
* `up-l1/utransport.adoc`
  * `dsn~utransport-send-refusal-order~1`
  * `dsn~utransport-send-handed-over~1`
  * `dsn~utransport-receive-least-recent~1`
  * `dsn~utransport-registerlistener-idempotent~2`
  * `dsn~utransport-unregisterlistener-no-self-wait~1`
* `up-l1/bindings/mqtt_5.adoc`
  * `dsn~up-transport-mqtt5-attributes-mapping~4`
  * `dsn~up-transport-mqtt5-ttl-receiver-expiry~1`
* `up-l1/bindings/zenoh.adoc`
  * `dsn~up-transport-zenoh-key-expr~2`
* `up-l1/bindings/cloudevents.adoc`
  * `dsn~ce-ttl-plevel-sender-range~1`
  * `dsn~ce-ttl-plevel-receiver-negative~1`
  * `dsn~cloudevents-uattributes-mapping-table~1`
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

/-- U06. The illustrated wildcard source is invalid as an API method subscription. -/
theorem wildcard_method_counterexample :
    (Pattern.mk (authorityOnly "*") (some ⟨"host",1,1,1,11⟩)).valid = false := by decide

/-- U06. For a specific method a valid source pattern works exactly at resource zero. -/
theorem method_filter (f u : Uri) (a : f.valid) (b : u.valid)
    (lo : 0 < u.resource) (hi : u.resource ≤ 32767) :
    (Pattern.mk f (some u)).valid = true ↔ f.resource = 0 := by
  simp [Pattern.valid, a, b]
  split <;> simp_all <;> omega

/-- U07. The two readings produce distinct refusal causes on the same valid Publish. -/
theorem destination_counterexample :
    publication.valid = true ∧
    gate { mapping := .mqttRemote } publication true = some .destination ∧
    gate { mapping := .mqttRemote } publication false = some .domain := by decide

/-- U07. An explicit earlier destination rule gives the MQTT result after validation. -/
theorem destination_precedes_domain (c : Config) (m : Message) (ok : m.valid)
    (remote : c.mapping = .mqttRemote) (missing : m.sink = none) :
    gate c m true = some .destination := by
  simp [gate, ok, remote, missing]

/-- U09. Waiting only for running calls cuts off an owed, nonexpiring delivery. -/
theorem cutoff_counterexample :
    queued.owed.length = 1 ∧ queued.running = [] ∧
    (unregister queued registration none false).1 = some .ok ∧
    (dispatch (unregister queued registration none false).2 1000).1 = none := by decide

/-- U09. The draining interpretation cannot complete while a matching call is owed. -/
theorem unregister_drains (s : Service) (k : Registration) (caller : Option Nat)
    (owed : s.owed.any (·.key == k)) :
    (unregister s k caller true).1 ≠ some .ok := by
  simp [unregister, owed]
  grind

/-- U10. Generated protobuf accessors collapse two distinct CloudEvents attributes. -/
theorem ttl_presence_counterexample :
    ttlAccessor none = ttlAccessor (some 0) ∧
    ((cloud publication).toOption.map CloudEvent.integers) ≠
    ((cloud { publication with ttl := some 0 }).toOption.map CloudEvent.integers) := by
  decide

/-- U10. Canonicalizing zero to omission permits a lossless TTL accessor round trip. -/
theorem canonical_ttl (x : Option Nat) (canonical : x ≠ some 0) :
    (if ttlAccessor x == 0 then none else some (ttlAccessor x)) = x := by
  cases x <;> simp_all [ttlAccessor]

/-- U11. Present empty trace metadata is lost on a valid Publish. -/
theorem empty_string_counterexample :
    publication.valid = true ∧ { publication with trace := some "" }.valid = true ∧
    properties publication = properties { publication with trace := some "" } := by
  exact ⟨by decide,by decide,rfl⟩

/-- U11. Excluding present empty strings restores the optional field unchanged. -/
theorem nonempty_round_trip (v : Option String) (h : v ≠ some "") : nonempty v = v := by
  cases v <;> simp_all [nonempty]

/-- U12. A valid in-vehicle Publish cannot meet an unconditional sink-property demand. -/
theorem required_sink_counterexample :
    publication.valid = true ∧ publication.sink = none ∧
    (properties publication).lookup "4" = none := by decide

/-- U12. Under the presence guard, property 4 encodes exactly the supplied sink. -/
theorem sink_property (m : Message) :
    (properties m).lookup "4" = m.sink.map Uri.render := by
  cases h : m.sink with
  | some u => simp [properties, property, h]; rfl
  | none =>
    simp [properties, property, h]
    rintro a b (⟨_, rfl⟩|⟨_, rfl⟩|⟨_, rfl⟩|⟨_, rfl⟩|⟨_, rfl⟩|⟨_, rfl⟩) <;> decide

end Classic
end UPProtocol.Transport
