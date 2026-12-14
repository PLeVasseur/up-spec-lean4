import UPProtocol.Spec.Basics.UUID
import UPProtocol.Thm.Basics.Hex

/-!
# Version-neutral UUIDs and a retained UUIDv7 issuer

## Main definitions
`UUID.parse?` reads text. `V7.pack` and `issue?` model one serialized issuer.

## Main theorems
`text_round_trip`, `valid_pack`, `fresh` and `history_unique` bound the claims.

## up-spec References
basics/uuid.adoc:29–31,163–165, `dsn~uuid-spec~2`, `req~uuid-hex-and-dash-read~1`.
basics/uattributes.adoc:302–307,342–350, `dsn~up-attributes-id~3`,
`dsn~up-attributes-ttl-timeout~3`.
-/

namespace UPProtocol.Basics

namespace UUID

/-- The zero and absent TTL encodings both disable expiry. -/
theorem never_expires (id : UUID) (now : Nat) :
    id.expired none now = false ∧ id.expired (some 0) now = false := by
  simp [expired]

/-- A positive TTL on a UUIDv7 permits the last millisecond, even at the maximum timestamp. -/
theorem timely (id : UUID) (ttl : Fin (2^32)) (positive : 0 < ttl.val) (v7 : id.isV7 = true)
    (now : Nat) : id.expired (some ttl) now = false ↔ now ≤ id.timestamp + ttl.val := by
  simp [expired, positive, v7]

/-- Only a strict overrun expires a positive TTL on a UUIDv7. -/
theorem expired_iff (id : UUID) (ttl : Fin (2^32)) (positive : 0 < ttl.val) (v7 : id.isV7 = true)
    (now : Nat) : id.expired (some ttl) now = true ↔ id.timestamp + ttl.val < now := by
  simp [expired, positive, v7]

/-- `dsn~up-attributes-ttl-timeout~3`. Under a positive TTL an ID that is not a UUIDv7 makes the
message ineligible at every receiving time, with no timestamp read from non-v7 bits. -/
theorem non_v7_ineligible (id : UUID) (ttl : Fin (2^32)) (positive : 0 < ttl.val)
    (other : id.isV7 = false) (now : Nat) : id.expired (some ttl) now = true := by
  simp [expired, positive, other]

/-- The hex-and-dash codec preserves both full words independently of version. -/
theorem text_round_trip (id : UUID) : parse? id.text = some id := by
  have split : (List.intercalate ['-'] id.groups).splitOn '-' = id.groups := by
    apply List.splitOn_intercalate
    · intro l h
      simp [groups] at h
      rcases h with rfl | rfl | rfl | rfl | rfl <;> exact (Hex.digits_shape _ _ _).2.2.2
    · simp [groups]
  have len (w n : Nat) := (Hex.digits_shape true w n).1
  have a := Hex.read_digits true 8 (id.msb.val / 2^32) 8 (by decide) (by decide) (by omega)
  have b := Hex.read_digits true 4 (id.msb.val / 65536 % 65536) 4
    (by decide) (by decide) (by omega)
  have c := Hex.read_digits true 4 (id.msb.val % 65536) 4 (by decide) (by decide) (by omega)
  have d := Hex.read_digits true 4 (id.lsb.val / 2^48) 4 (by decide) (by decide) (by omega)
  have e := Hex.read_digits true 12 (id.lsb.val % 2^48) 12 (by decide) (by decide) (by omega)
  simp only [parse?, text, String.toList_ofList, split]
  simp [groups, len, a, b, c, d, e, -Nat.reducePow, guard]
  have hi : id.msb.val / 2^32 * 2^32 + id.msb.val / 65536 % 65536 * 65536 +
      id.msb.val % 65536 = id.msb.val := by omega
  have lo : id.lsb.val / 2^48 * 2^48 + id.lsb.val % 2^48 = id.lsb.val := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  rw [hi, lo, Fin.ofNat_val_eq_self, Fin.ofNat_val_eq_self]

end UUID

namespace V7

/-- No timestamp bit is lost by packing. -/
theorem timestamp_pack (x : V7) : x.pack.timestamp = x.unixMs.val := by
  simp only [UUID.timestamp, pack, Fin.val_ofNat]
  omega

/-- Every generated word pair has the version and RFC variant bits in place. -/
theorem valid_pack (x : V7) : x.pack.isV7 = true := by
  simp [UUID.isV7, UUID.version, UUID.variant, pack, Fin.val_ofNat]
  omega

/-- Both variable fields survive encoding independently of the time and header bits. -/
theorem payload_pack (x : V7) :
    x.pack.msb.val % 4096 = x.randA.val ∧ x.pack.lsb.val % 2^62 = x.randB.val := by
  simp only [pack, Fin.val_ofNat]
  omega

/-- Later Unix milliseconds sort later regardless of either random field. -/
theorem later_key (a b : V7) (h : a.unixMs < b.unixMs) : a.pack.key < b.pack.key := by
  simp only [UUID.key, pack, Fin.val_ofNat]
  omega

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
    simp only [UUID.key, pack, Fin.val_ofNat, same.1]
    omega
  · contradiction

/-- A nonempty sequence of serialized, successful issuances. -/
inductive Advances : V7 → V7 → Prop where
  /-- One committed advance. -/
  | one {a b now bits} : a.next? now bits = some b → Advances a b
  /-- Append a committed advance. -/
  | more {a b c now bits} : Advances a b → b.next? now bits = some c → Advances a c

/-- No successful nonempty run can repeat an earlier ID, even with repeated entropy. -/
theorem fresh (a b : V7) (run : Advances a b) : a.pack.key < b.pack.key := by
  induction run with
  | one h => exact (next_increases _ _ _ _ h).2
  | more _ h ih => exact Nat.lt_trans ih (next_increases _ _ _ _ h).2

end V7

/-- Independent histories with different predecessors can collide on their next sample. -/
theorem issuer_collision :
    issue? [⟨1, 0, 0⟩] 1 3 42 = some ⟨3, 0, 42⟩ ∧
    issue? [⟨2, 7, 2⟩] 1 3 42 = some ⟨3, 0, 42⟩ := by decide

/-- A mismatched revision or out-of-range sample is refused before narrowing. -/
theorem sample_rejected (log : History) (r t b : Nat)
    (h : r ≠ log.length ∨ t ≥ 2^48 ∨ b ≥ 2^62) : issue? log r t b = none := by
  unfold issue?
  split <;> first | rfl | omega

/-- A successful commit strictly dominates every member of a retained ordered log. -/
theorem commit_ordered (log : History) (r t b : Nat)
    (h : log.Pairwise (fun a c => c.pack.key < a.pack.key)) :
    (commit log r t b).Pairwise (fun a c => c.pack.key < a.pack.key) := by
  unfold commit
  split
  · exact h
  rename_i z hz
  cases log with
  | nil => simp
  | cons a xs =>
    unfold issue? at hz
    split at hz
    · have lt := (V7.next_increases a z _ _ hz).2
      refine List.pairwise_cons.mpr ⟨?_, h⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hm
      · exact lt
      · exact Nat.lt_trans ((List.pairwise_cons.mp h).1 _ hm) lt
    · contradiction

/-- A serialized run from empty, including failed attempts, never repeats an ID. -/
theorem history_unique (samples : List (Nat × Nat × Nat)) :
    ((samples.foldl (fun l s => commit l s.1 s.2.1 s.2.2) []).map V7.pack).Nodup := by
  suffices ∀ l : History, l.Pairwise (fun a c => c.pack.key < a.pack.key) →
      (samples.foldl (fun l s => commit l s.1 s.2.1 s.2.2) l).Pairwise
        (fun a c => c.pack.key < a.pack.key) by
    rw [List.Nodup, List.pairwise_map]
    apply (this [] .nil).imp
    intro a b lt eq
    exact (Nat.ne_of_lt lt) (congrArg UUID.key (Eq.symm eq))
  induction samples with
  | nil => exact fun _ h => h
  | cons s _ ih => exact fun l h => ih _ (commit_ordered l s.1 s.2.1 s.2.2 h)

end UPProtocol.Basics
