import UPProtocol.Spec.Wires.Profile

/-!
# Profile 1 headers, CRC-64/XZ and checked sequence reservation

## Main definitions
Use `reserve` and `finish` for senders. `verifySerialized` covers all physical payload bytes.

## Main theorems
`single_byte_detected` and `corruption_first` concern integrity, not authentication.

## up-spec References
* up-l1/wires/e2e-profile-v1/common-header-and-crc.adoc
  (oft-sid req~wire-e2e-common-profile-v1~1, req~wire-e2e-common-crc-parameters~1,
  req~wire-e2e-common-crc-stored-big-endian~1, req~wire-e2e-common-crc-scope~1,
  req~wire-e2e-common-serialized-coverage~1, req~wire-e2e-common-corrupt-response-tuples~1,
  req~wire-e2e-common-no-truncation~1, req~wire-e2e-common-never-truncated~1,
  req~wire-e2e-common-refusal-by-name~1).
* up-l1/wires/e2e/frame-checks-and-refusals.adoc (req~wire-e2e-length-crc-corrupt~1,
  req~wire-e2e-corrupt-first~1, req~wire-e2e-undeclared-before-mismatch~1).
-/

namespace UPProtocol.Wires

/-- The width parameter determines the byte count even for zero. -/
@[simp] theorem length_write_le (w n : Nat) : (writeLE w n).length = w := by
  induction w generalizing n <;> simp_all [writeLE]

/-- The width parameter determines the big-endian byte count even for zero. -/
@[simp] theorem length_write_be (w n : Nat) : (writeBE w n).length = w := by
  simp [writeBE]

/-- Every in-range unsigned word survives a little-endian round trip. -/
theorem read_write_le (w n : Nat) (fits : n < 256 ^ w) : readLE (writeLE w n) = n := by
  induction w generalizing n with
  | zero => simp at fits; simp [writeLE, readLE, fits]
  | succ w ih =>
    rw [Nat.pow_succ, Nat.mul_comm] at fits
    simp only [writeLE, readLE, ih _ (Nat.div_lt_of_lt_mul fits), BitVec.toNat_ofNat]
    exact Nat.mod_add_div n 256

/-- Big-endian storage preserves the full value when the width check succeeds. -/
theorem read_write_be (w n : Nat) (fits : n < 256 ^ w) : readBE (writeBE w n) = n := by
  simpa [readBE, writeBE] using read_write_le w n fits

namespace E2E

/-- The result's high bit recovers the old low bit. The shift retains the rest. -/
theorem bit_step_injective : Function.Injective bitStep := by
  intro x y h
  have recover (r : BitVec 64) : (bitStep r).getLsbD 63 = r.getLsbD 0 := by
    rw [bitStep, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_of_ge r (1 + 63) (show 64 ≤ 1 + 63 by decide)]
    cases r.getLsbD 0 <;> decide
  have low : x.getLsbD 0 = y.getLsbD 0 := by rw [← recover, ← recover y, h]
  unfold bitStep at h
  rw [low, BitVec.xor_left_inj] at h
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  cases i with
  | zero => exact low
  | succ j =>
    simpa only [BitVec.getLsbD_ushiftRight, Nat.add_comm 1 j] using
      congrArg (fun z : BitVec 64 => z.getLsbD j) h

/-- Iterating the invertible shift preserves distinct registers. -/
theorem steps_injective (n : Nat) : Function.Injective (steps n) := by
  induction n with
  | zero => exact fun _ _ h => h
  | succ _ ih => exact fun _ _ h => bit_step_injective (ih h)

/-- A common suffix cannot merge two CRC register states. -/
theorem suffix_injective (bs : Bytes) : Function.Injective (fun r => bs.foldl feed r) := by
  induction bs with
  | nil => exact fun _ _ h => h
  | cons b _ ih =>
    intro x y h
    exact (BitVec.xor_left_inj _).mp (steps_injective 8 (ih h))

/-- Changing exactly one covered byte changes the CRC, for any prefix and suffix. -/
theorem single_byte_detected (before after : Bytes) {a b : Octet} (diff : a ≠ b) :
    crc (before ++ a :: after) ≠ crc (before ++ b :: after) := by
  intro h
  simp only [crc, BitVec.xor_left_inj, List.foldl_append, List.foldl_cons] at h
  have mixed := steps_injective 8 (suffix_injective after h)
  have same := (BitVec.xor_right_inj _).mp mixed
  apply diff
  simpa only [BitVec.setWidth_setWidth_of_le _ (show 8 ≤ 64 by decide), BitVec.setWidth_eq]
    using congrArg (BitVec.setWidth 8) same

/-- The CRC starts at offset 24 on topics and 40 on requests for all field values. -/
theorem crc_offset (o : Origin) (p : BitVec 32) (rpc : Bool) :
    (originHeader o p rpc).length + 8 = headerSize (if rpc then .request else .topic) := by
  cases rpc <;> simp [originHeader, common, writeBE, headerSize]

/-- An undeclared number wins even if it also differs from the expected ID. -/
theorem undeclared_first (b : Numbers) (n : Nat) (h : n ∉ b.declared) :
    classifyID b n = some .undeclaredID := by simp [classifyID, h]

/-- The numerical gate alone establishes both number checks, without authenticating metadata. -/
theorem numerical_sound (b : Numbers) (n : Nat) :
    classifyID b n = none ↔ n ∈ b.declared ∧ n = b.expected := by
  by_cases h : n ∈ b.declared <;> simp [classifyID, h]

/-- No identity outcome masks an integrity error. -/
theorem corruption_first (k : Kind) (n : Numbers) (f : Bytes) :
    verifySerialized k n f = some .corrupt ↔
      integrity k f (f.drop (headerSize k)) true = false := by
  unfold verifySerialized
  split <;> simp_all [classifyID]
  split <;> simp

/-- Physical substitution after H with the original stored CRC always trips corruption. -/
theorem serialized_byte_change (k : Kind) (n : Numbers) (h pre post : Bytes)
    (len : h.length = headerSize k) (a b : Octet) (diff : a ≠ b)
    (ok : verifySerialized k n (h ++ (pre ++ a :: post)) = none) :
    verifySerialized k n (h ++ (pre ++ b :: post)) = some .corrupt := by
  have size : headerSize k - 8 + 8 = headerSize k := by cases k <;> decide
  have saved (tail : Bytes) : stored k (h ++ tail) = stored k h := by
    unfold stored field
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length]
    rw [List.length_drop]
    omega
  have extract (x : Octet)
      (good : integrity k (h ++ (pre ++ x :: post))
        ((h ++ (pre ++ x :: post)).drop (headerSize k)) true = true) :
      (crc ((h.take (headerSize k - 8) ++ pre) ++ x :: post)).toNat = stored k h := by
    have cs := of_decide_eq_true ((Bool.and_eq_true _ _).mp good).2
    rw [List.take_append_of_le_length (by omega), List.drop_left' len, saved] at cs
    rwa [List.append_assoc]
  rw [corruption_first]
  unfold verifySerialized at ok
  split at ok
  · rename_i accepted
    cases eq : integrity k _ _ true with
    | false => rfl
    | true =>
      exact absurd (BitVec.eq_of_toNat_eq ((extract a accepted).trans (extract b eq).symm))
        (single_byte_detected _ _ diff)
  · contradiction

/-- DC3 includes torn copies only with an actual CRC mismatch. This covers a change to
the stored check as well as a mismatch produced by one or more protected bytes. -/
theorem mismatch_rejected (k : Kind) (bs payload : Bytes) (row : Bool)
    (bad : (crc (bs.take (headerSize k - 8) ++ payload)).toNat ≠ stored k bs) :
    integrity k bs payload row = false := by simp [integrity,bad]

/-- A successful reservation advances exactly once and prevents overlapping reservations. -/
theorem reserve_once (s t : Sender) (ok : reserve s = .ok t) :
    s.next < 2^48 ∧ t.next = s.next + 1 ∧ reserve t = .error .overlap ∧
      t.start = s.start ∧ t.entropy = s.entropy := by
  unfold reserve at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  obtain rfl := Except.ok.inj ok
  exact ⟨by omega, rfl, rfl, rfl, rfl⟩

/-- Post-reservation failure unlocks without refunding a counter. -/
theorem failed_consumes (s t : Sender) (rpc : Bool) (ok : reserve s = .ok t) :
    (finish t rpc none).1.next = s.next + 1 ∧ (finish t rpc none).1.busy = false :=
  ⟨(reserve_once s t ok).2.1, rfl⟩

/-- Every byte slice interpreted as a little-endian integer fits its exact width. -/
theorem read_bound (bs : Bytes) : readLE bs < 256 ^ bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    have small : b.toNat < 256 := b.isLt
    rw [readLE,List.length_cons,Nat.pow_succ]
    omega

/-- Successful physical reads and even short slices cannot introduce an oversized field. -/
theorem field_bound (bs : Bytes) (off n : Nat) : field bs off n < 256 ^ n := by
  apply Nat.lt_of_lt_of_le (read_bound _)
  apply Nat.pow_le_pow_right (by decide)
  rw [List.length_reverse,List.length_take]
  exact Nat.min_le_left _ _

/-- The wire stamp always lies inside the representable state invariant. -/
theorem stamp_width (bs : Bytes) : (stamp bs).counter < 2^48 ∧ (stamp bs).incarnation < 2^80 :=
  ⟨field_bound bs 8 6,field_bound bs 14 10⟩

/-- The reserved origin recovers the original untruncated counter at every successful lock. -/
theorem reservation_exact (s t : Sender) (h : reserve s = .ok t) :
    ∃ o, reserved t = some o ∧ o.counter.toNat = s.next ∧ o.dataID = s.dataID := by
  have width := (reserve_once _ _ h).1
  unfold reserve at h
  split at h
  · contradiction
  split at h
  · contradiction
  cases h
  unfold reserved
  rw [ite_eq_left (by simp; omega)]
  refine ⟨_,rfl,?_,rfl⟩
  simp [BitVec.toNat_ofNat,Nat.mod_eq_of_lt width]

/-- Field-level response validation accepts exactly the legal response tuple rows. -/
theorem check_response_fields_iff (result status refusal : Nat) :
    (checkResponseFields result status refusal).isOk = true ↔
      responseTuple result status refusal = true := by
  match result with
  | 0 =>
    simp only [checkResponseFields, responseTuple]
    by_cases hs : status = 0 <;> by_cases hr : refusal = 0 <;>
      simp [hs, hr, Except.isOk, Except.toBool]
  | 1 =>
    simp only [checkResponseFields, responseTuple]
    by_cases hs : 1 ≤ status ∧ status ≤ 16 <;> by_cases hr : refusal = 0 <;>
      simp [hs, hr, Except.isOk, Except.toBool]
  | 2 | 3 =>
    simp only [checkResponseFields, responseTuple]
    by_cases hs : status = 10 <;> by_cases hr : 1 ≤ refusal ∧ refusal ≤ 7 <;>
      simp [hs, hr, Except.isOk, Except.toBool]
  | _ + 4 =>
    simp [checkResponseFields, responseTuple, Except.isOk, Except.toBool]

/-- An oversized server Data-ID is refused by its own field name before transmission. -/
theorem reply_header_refuses_server_id (r : Reply) (extent : Nat)
    (hext : extent < 2^32) (hbad : r.server ≥ 2^32) :
    replyHeader r extent = .error (.fieldOutOfRange .serverDataID) := by
  have h1 : ¬ extent ≥ 2^32 := Nat.not_le.mpr hext
  simp [replyHeader, h1, hbad, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind]

/-- An oversized echoed client Source ID is refused by its own field name, distinct from server. -/
theorem reply_header_refuses_client_id (r : Reply) (extent : Nat)
    (hext : extent < 2^32) (hsrv : r.server < 2^32) (hbad : r.client ≥ 2^32) :
    replyHeader r extent = .error (.fieldOutOfRange .clientSourceID) := by
  have h1 : ¬ extent ≥ 2^32 := Nat.not_le.mpr hext
  have h2 : ¬ r.server ≥ 2^32 := Nat.not_le.mpr hsrv
  simp [replyHeader, h1, h2, hbad, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind]

/-- An oversized echoed 48-bit counter is refused by its own field name. -/
theorem reply_header_refuses_counter (r : Reply) (extent : Nat)
    (hext : extent < 2^32) (hsrv : r.server < 2^32) (hcli : r.client < 2^32)
    (hbad : r.sent.counter ≥ 2^48) :
    replyHeader r extent = .error (.fieldOutOfRange .counter) := by
  have h1 : ¬ extent ≥ 2^32 := Nat.not_le.mpr hext
  have h2 : ¬ r.server ≥ 2^32 := Nat.not_le.mpr hsrv
  have h3 : ¬ r.client ≥ 2^32 := Nat.not_le.mpr hcli
  simp [replyHeader, h1, h2, h3, hbad, throw, throwThe, MonadExceptOf.throw, Bind.bind,
    Except.bind]

/-- An oversized echoed 80-bit incarnation is refused by its own field name. -/
theorem reply_header_refuses_incarnation (r : Reply) (extent : Nat)
    (hext : extent < 2^32) (hsrv : r.server < 2^32) (hcli : r.client < 2^32)
    (hcnt : r.sent.counter < 2^48) (hbad : r.sent.incarnation ≥ 2^80) :
    replyHeader r extent = .error (.fieldOutOfRange .incarnation) := by
  have h1 : ¬ extent ≥ 2^32 := Nat.not_le.mpr hext
  have h2 : ¬ r.server ≥ 2^32 := Nat.not_le.mpr hsrv
  have h3 : ¬ r.client ≥ 2^32 := Nat.not_le.mpr hcli
  have h4 : ¬ r.sent.counter ≥ 2^48 := Nat.not_le.mpr hcnt
  simp [replyHeader, h1, h2, h3, h4, hbad, throw, throwThe, MonadExceptOf.throw, Bind.bind,
    Except.bind]

/-- An out-of-range result code (> 3, including 256) is refused by its own field name. -/
theorem reply_header_refuses_result (r : Reply) (extent : Nat)
    (hext : extent < 2^32) (hsrv : r.server < 2^32) (hcli : r.client < 2^32)
    (hcnt : r.sent.counter < 2^48) (hinc : r.sent.incarnation < 2^80) (hbad : r.result ≥ 4) :
    replyHeader r extent = .error (.fieldOutOfRange .result) := by
  have h1 : ¬ extent ≥ 2^32 := Nat.not_le.mpr hext
  have h2 : ¬ r.server ≥ 2^32 := Nat.not_le.mpr hsrv
  have h3 : ¬ r.client ≥ 2^32 := Nat.not_le.mpr hcli
  have h4 : ¬ r.sent.counter ≥ 2^48 := Nat.not_le.mpr hcnt
  have h5 : ¬ r.sent.incarnation ≥ 2^80 := Nat.not_le.mpr hinc
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hbad
  have hres : checkResponseFields r.result r.status.toNat r.refusal =
      .error (.fieldOutOfRange .result) := by
    rw [hk, Nat.add_comm]
    rfl
  simp [replyHeader, Reply.checkFields, h1, h2, h3, h4, h5, hres, Bind.bind, Except.bind]

/-- `req~wire-e2e-common-refusal-by-name~1`: the shared producer-side tuple check names an
out-of-range result (`> 3`) as `.result`, independently of any body. Both response producers run
it before body dispatch. -/
theorem reply_check_fields_result (r : Reply) (hbad : r.result ≥ 4) :
    r.checkFields = .error (.fieldOutOfRange .result) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hbad
  unfold Reply.checkFields
  rw [hk, Nat.add_comm]
  rfl

/-- A checked method prefix always occupies exactly 40 bytes, so with the 8-byte CRC a reply
frame is `48` bytes plus its body. -/
theorem reply_header_length (r : Reply) (e : Nat) (front : Bytes)
    (h : replyHeader r e = .ok front) : front.length = 40 := by
  unfold replyHeader at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals try simp at h
  all_goals (subst h; simp)

/-- An out-of-range ordinary status (0, 17, or high-bit-set `0x8001`) is refused as `.status`. -/
theorem check_response_fields_refuses_status (status refusal : Nat)
    (hbad : ¬ (1 ≤ status ∧ status ≤ 16)) :
    checkResponseFields 1 status refusal = .error (.fieldOutOfRange .status) := by
  simp [checkResponseFields, hbad]

/-- An out-of-range refusal kind (`0` or `≥ 8`) on a wire refusal row is refused as
`.refusalKind`. -/
theorem check_response_fields_refuses_kind (result refusal : Nat)
    (hrow : result = 2 ∨ result = 3) (hbad : ¬ (1 ≤ refusal ∧ refusal ≤ 7)) :
    checkResponseFields result 10 refusal = .error (.fieldOutOfRange .refusalKind) := by
  rcases hrow with rfl | rfl <;> simp [checkResponseFields, hbad]

-- Boundary tests for every header echo and response component
-- (`req~wire-e2e-common-refusal-by-name~1`).
private def sendErrOf {α : Type} : Except SendError α → Option SendError
  | .error e => some e
  | .ok _ => none
private def maxReply : Reply :=
  ⟨2^32 - 1, 2^32 - 1, ⟨2^48 - 1, 2^80 - 1⟩, 0, .ok, 0⟩
#guard (replyHeader maxReply (2^32 - 1)).isOk
#guard sendErrOf (replyHeader maxReply (2^32)) == some .extent
#guard sendErrOf (replyHeader { maxReply with server := 2^32 } 48) ==
  some (.fieldOutOfRange .serverDataID)
#guard sendErrOf (replyHeader { maxReply with client := 2^32 } 48) ==
  some (.fieldOutOfRange .clientSourceID)
#guard sendErrOf (replyHeader { maxReply with sent := ⟨2^48, 0⟩ } 48) ==
  some (.fieldOutOfRange .counter)
#guard sendErrOf (replyHeader { maxReply with sent := ⟨0, 2^80⟩ } 48) ==
  some (.fieldOutOfRange .incarnation)
#guard sendErrOf (replyHeader { maxReply with result := 256 } 48) ==
  some (.fieldOutOfRange .result)
#guard sendErrOf (replyHeader { maxReply with result := 1, status := .ok, refusal := 0 } 48) ==
  some (.fieldOutOfRange .status)
#guard sendErrOf (replyHeader { maxReply with result := 2, status := .aborted, refusal := 0 } 48) ==
  some (.fieldOutOfRange .refusalKind)
#guard sendErrOf (replyHeader { maxReply with result := 3, status := .aborted, refusal := 8 } 48) ==
  some (.fieldOutOfRange .refusalKind)
#guard (replyHeader { maxReply with result := 1, status := .unauthenticated, refusal := 0 } 48).isOk
#guard (replyHeader { maxReply with result := 3, status := .aborted, refusal := 7 } 48).isOk
#guard sendErrOf (checkResponseFields 1 17 0) == some (.fieldOutOfRange .status)
#guard sendErrOf (checkResponseFields 1 0x8001 0) == some (.fieldOutOfRange .status)
#guard sendErrOf (checkResponseFields 2 10 0) == some (.fieldOutOfRange .refusalKind)
#guard sendErrOf (checkResponseFields 3 10 8) == some (.fieldOutOfRange .refusalKind)

end E2E
end UPProtocol.Wires
