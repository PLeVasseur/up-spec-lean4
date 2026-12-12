import UPProtocol.Prelude

/-!
# UUIDv7 generation, ordering and message lifetime
`basics/uuid.adoc` — `req~uuid-type~2`, `req~uuid-proto-read~1`, `dsn~uuid-spec~2`.
`basics/uattributes.adoc` — `dsn~up-attributes-id~2`, `dsn~up-attributes-creation-time~1`,
`dsn~up-attributes-ttl-timeout~2`, `dsn~up-attributes-ttl~2`, `dsn~up-attributes-ttl-default~1`.
The pre-decoded words follow `up-core-api/uprotocol/v1/uuid.proto`.
-/

namespace UPProtocol.Basics

/-- Protobuf can carry two unsigned 64-bit words even when the UUID is not v7. -/
structure UUID where
  msb : Fin (2^64)
  lsb : Fin (2^64)
  deriving DecidableEq, Repr

/-- UUIDv7 fields, before inserting the version and variant. -/
structure V7 where
  unixMs : Fin (2^48)
  randA : Fin 4096
  randB : Fin (2^62)
  deriving DecidableEq, Repr

namespace UUID

/-- High 48 bits in Unix milliseconds. Interpret as creation time only after checking v7. -/
def timestamp (id : UUID) : Nat := id.msb.val / 65536

/-- Bits 48 through 51 in network order. -/
def version (id : UUID) : Nat := id.msb.val / 4096 % 16

/-- The leading two bits of the second word. -/
def variant (id : UUID) : Nat := id.lsb.val / 2^62

/-- The message ID and response correlation ID must both pass this check. -/
def isV7 (id : UUID) : Bool := id.version == 7 && id.variant == 0b10

/-- Unsigned big-endian 128-bit comparison key. -/
def key (id : UUID) : Nat := id.msb.val * 2^64 + id.lsb.val

/-- Expiry is measured on the receiving clock from this message's own ID. -/
def expired (id : UUID) (ttl : Option (Fin (2^32))) (now : Nat) : Bool :=
  let duration := (ttl.getD 0).val
  decide (0 < duration ∧ id.timestamp + duration < now)

/-- The zero and absent TTL encodings both disable expiry. -/
theorem never_expires (id : UUID) (now : Nat) :
    id.expired none now = false ∧ id.expired (some 0) now = false := by
  simp [expired]

/-- A positive TTL permits the last millisecond, even at the maximum timestamp. -/
theorem timely (id : UUID) (ttl : Fin (2^32)) (positive : 0 < ttl.val) (now : Nat) :
    id.expired (some ttl) now = false ↔ now ≤ id.timestamp + ttl.val := by
  simp [expired, positive]

/-- Only a strict overrun expires a positive TTL. -/
theorem expired_iff (id : UUID) (ttl : Fin (2^32)) (positive : 0 < ttl.val) (now : Nat) :
    id.expired (some ttl) now = true ↔ id.timestamp + ttl.val < now := by
  simp [expired, positive]

end UUID

namespace V7

/-- Lay out 48 time bits, 0111, 12 counter bits, 10 and 62 entropy bits. -/
def pack (x : V7) : UUID :=
  ⟨⟨x.unixMs.val * 65536 + 7 * 4096 + x.randA.val, by omega⟩,
   ⟨2 * 2^62 + x.randB.val, by omega⟩⟩

/-- No timestamp bit is lost by packing. -/
theorem timestamp_pack (x : V7) : x.pack.timestamp = x.unixMs.val := by
  simp only [UUID.timestamp, pack]
  omega

/-- Every generated word pair has the version and RFC variant bits in place. -/
theorem valid_pack (x : V7) : x.pack.isV7 = true := by
  simp [UUID.isV7, UUID.version, UUID.variant, pack]
  omega

/-- Both variable fields survive encoding independently of the time and header bits. -/
theorem payload_pack (x : V7) :
    x.pack.msb.val % 4096 = x.randA.val ∧ x.pack.lsb.val % 2^62 = x.randB.val := by
  simp only [pack]
  omega

/-- Later Unix milliseconds sort later regardless of either random field. -/
theorem later_key (a b : V7) (h : a.unixMs < b.unixMs) : a.pack.key < b.pack.key := by
  simp only [UUID.key, pack]
  omega

-- SPEC-GAP [L01-GAP-01]: The snapshot requires freshness but gives no cross-issuer
-- uniqueness or rollback mechanism. Use a single serialized issuer with retained
-- state, reject rollback and counter overflow, and source randB externally.
/-- One monotonic issuer uses rand_a as a per-millisecond counter. None means no ID issued. -/
def next? (previous : V7) (now : Fin (2^48)) (entropy : Fin (2^62)) : Option V7 :=
  if previous.unixMs < now then some ⟨now, 0, entropy⟩
  else if h : now = previous.unixMs ∧ previous.randA.val + 1 < 4096 then
    some ⟨now, ⟨previous.randA.val + 1, h.2⟩, entropy⟩
  else none

/-- Every successful step has the sampled time and strictly increases the full UUID. -/
theorem next_increases (a b : V7) (now : Fin (2^48)) (entropy : Fin (2^62))
    (h : a.next? now entropy = some b) :
    b.pack.timestamp = now.val ∧ a.pack.key < b.pack.key := by
  rw [timestamp_pack]
  unfold next? at h
  split at h
  · cases h
    exact ⟨rfl, later_key _ _ (by assumption)⟩
  split at h
  · cases h
    refine ⟨rfl, ?_⟩
    rename_i same
    simp only [UUID.key, pack, same.1]
    omega
  · contradiction

/-- A sequence of successful steps in one issuer, including at least one generation. -/
inductive Advances : V7 → V7 → Prop where
  | one {a b now bits} : a.next? now bits = some b → Advances a b
  | more {a b c now bits} : Advances a b → b.next? now bits = some c → Advances a c

/-- No successful nonempty run can repeat an earlier ID, even with repeated entropy. -/
theorem fresh (a b : V7) (run : Advances a b) : a.pack.key < b.pack.key := by
  induction run with
  | one h => exact (next_increases _ _ _ _ h).2
  | more _ h ih => exact Nat.lt_trans ih (next_increases _ _ _ _ h).2

private def sample : V7 := ⟨0x0190F0A41B2C, 0xD3E, 0x0F40123456789ABC⟩
private def first : V7 := ⟨1000, 0, 42⟩
private def lastTick : V7 := ⟨1000, 4095, 42⟩

#guard sample.pack = UUID.mk 0x0190F0A41B2C7D3E 0x8F40123456789ABC
#guard sample.pack.timestamp = 1722024205100
#guard sample.pack.isV7
#guard !(UUID.mk 0x550E8400E29B41D4 0xA716446655440000).isV7
#guard !(UUID.mk 0x7000 0xC000000000000000).isV7
#guard first.next? 1000 0 = some ⟨1000, 1, 0⟩
#guard first.next? 999 1 = none
#guard lastTick.next? 1000 1 = none
#guard lastTick.next? 1001 1 = some ⟨1001, 0, 1⟩
#guard !first.pack.expired none 1000000
#guard !first.pack.expired (some 0) 1000000
#guard !first.pack.expired (some 500) 1500
#guard first.pack.expired (some 500) 1501
#guard !(V7.mk 0xFFFFFFFFFFFF 0 0).pack.expired (some 0xFFFFFFFF) (0xFFFFFFFFFFFF + 0xFFFFFFFF)

end V7
end UPProtocol.Basics
