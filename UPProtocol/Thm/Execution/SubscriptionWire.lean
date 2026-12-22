import UPProtocol.Spec.Execution.SubscriptionWire

/-!
# Versioned uSubscription wire-tag, decode, timestamp and v3-attribute proofs

Universal behavioral and boundary characterizations for `tag`, `decode`, `decodeTimestamp` and
`v3Fields`.

## Main theorems

* `tag_v3_exact`, `tag_v4_eq_succ_v3`, `tag_injective`, `tag_bounds`, `tag_ordered`.
* `decode_tag_round_trip`, `decode_v3_exact`, `decode_v4_exact`, `decode_none_default`,
  `decode_eq_some_iff`, `decode_out_of_range`.
* `decodeTimestamp_valid`, `decodeTimestamp_neg_seconds`, `decodeTimestamp_seconds_overflow`,
  `decodeTimestamp_neg_nanos`, `decodeTimestamp_nanos_overflow`, `decodeTimestamp_off_grid`,
  `decodeTimestamp_le_maxTimestamp`.
* `v3Fields_empty`, `v3Fields_eq_nil_iff`, `v3Fields_nonempty_exact`,
  `v3Fields_with_expiry_tag`, `v3Fields_with_details_tag`, `v3Fields_with_period_tag`.

## up-spec References

* `up-l3/usubscription/v3/README.adoc`
* `up-l3/usubscription/v4/topics-states-and-notifications.adoc`
* `dsn~usubscription-v4-subscription-expiration-granularity~2`
* `req~usubscription-v4-subscribe-expiration-off-grid-rejected~1`
-/

namespace UPProtocol.Execution.Subscription

/-! ### `tag` universal theorems -/

/-- Exact v3 wire code points for all three client relations (`0`, `1`, `2`). -/
theorem tag_v3_exact (r : Relation) :
    tag .v3 r = match r with
      | .off => 0
      | .pending => 1
      | .active => 2 := by
  cases r <;> rfl

/-- Every v4 wire code point is shifted by exactly `+1` relative to v3 (`1`, `2`, `3`). -/
theorem tag_v4_eq_succ_v3 (r : Relation) : tag .v4 r = tag .v3 r + 1 := by
  cases r <;> rfl

/-- `tag v` is injective on `Relation` for every protocol version `v`. -/
theorem tag_injective (v : Version) (r1 r2 : Relation) (h : tag v r1 = tag v r2) :
    r1 = r2 := by
  cases v <;> cases r1 <;> cases r2 <;> simp [tag] at h <;> rfl

/-- Exact range bounds for `tag` in both v3 (`≤ 2`) and v4 (`1..3`). -/
theorem tag_bounds (v : Version) (r : Relation) :
    (v = .v3 → tag v r ≤ 2) ∧ (v = .v4 → 1 ≤ tag v r ∧ tag v r ≤ 3) := by
  cases v <;> cases r <;> simp [tag]

/-- For every protocol version, the three client relation code points are ordered
`off < pending < active`. -/
theorem tag_ordered (v : Version) :
    tag v .off < tag v .pending ∧ tag v .pending < tag v .active := by
  cases v <;> simp [tag]

/-! ### `decode` universal theorems (100% constructor pinning) -/

/-- Every `(v, r)` pair round-trips through `tag` and `decode`. -/
theorem decode_tag_round_trip (v : Version) (r : Relation) :
    decode v (some (tag v r)) = some r := by
  cases v <;> cases r <;> rfl

/-- Exact v3 decoding table pinning `.off`, `.pending`, `.active` and out-of-range `none`. -/
theorem decode_v3_exact (n : Nat) :
    decode .v3 (some n) =
      if n = 0 then some .off
      else if n = 1 then some .pending
      else if n = 2 then some .active
      else none := by
  unfold decode
  simp [tag]

/-- Exact v4 decoding table pinning `0 → none`, `.off`, `.pending`, `.active` and `≥ 4 → none`. -/
theorem decode_v4_exact (n : Nat) :
    decode .v4 (some n) =
      if n = 1 then some .off
      else if n = 2 then some .pending
      else if n = 3 then some .active
      else none := by
  unfold decode
  simp [tag]

/-- Omitted wire status (`none`, defaulting to `0`) decodes to `.off` in v3 and `none` in v4. -/
theorem decode_none_default (v : Version) :
    decode v none = match v with
      | .v3 => some .off
      | .v4 => none := by
  cases v <;> rfl

/-- Complete iff characterization of `decode`: succeeds with `r` iff `field.getD 0 = tag v r`. -/
theorem decode_eq_some_iff (v : Version) (field : Option Nat) (r : Relation) :
    decode v field = some r ↔ field.getD 0 = tag v r := by
  unfold decode
  cases v <;> cases r <;> simp only [tag, beq_iff_eq] <;>
    repeat' first | split | simp | omega | constructor <;> intro h <;> simp_all <;> omega

/-- Every out-of-range code point (`≥ 3` for v3; `0` or `≥ 4` for v4) decodes to `none`. -/
theorem decode_out_of_range (v : Version) (n : Nat)
    (hOut : (v = .v3 ∧ 3 ≤ n) ∨ (v = .v4 ∧ (n = 0 ∨ 4 ≤ n))) :
    decode v (some n) = none := by
  rcases hOut with ⟨rfl, hGe⟩ | ⟨rfl, hCase⟩
  · have h0 : n ≠ 0 := by omega
    have h1 : n ≠ 1 := by omega
    have h2 : n ≠ 2 := by omega
    simp [decode, tag, h0, h1, h2]
  · rcases hCase with rfl | hGe
    · rfl
    · have h1 : n ≠ 1 := by omega
      have h2 : n ≠ 2 := by omega
      have h3 : n ≠ 3 := by omega
      simp [decode, tag, h1, h2, h3]

/-! ### `decodeTimestamp` exact relational boundary and grid theorems -/

/-- Every in-domain whole-millisecond `(seconds, nanos)` pair (including exact boundaries
`seconds = 0`, `seconds = 253402300799`, `nanos = 0`, `nanos = 999000000`) decodes to
`seconds.toNat * 1000 + nanos.toNat / 1000000`. -/
theorem decodeTimestamp_valid (seconds nanos : Int)
    (hs0 : 0 ≤ seconds) (hsMax : seconds ≤ 253402300799)
    (hn0 : 0 ≤ nanos) (hnMax : nanos < 1000000000)
    (hGrid : nanos % 1000000 = 0) :
    decodeTimestamp seconds nanos = some (seconds.toNat * 1000 + nanos.toNat / 1000000) := by
  simp [decodeTimestamp, hs0, hsMax, hn0, hnMax, hGrid]

/-- Any negative `seconds` (including exact boundary `-1`) is rejected by `decodeTimestamp`. -/
theorem decodeTimestamp_neg_seconds (seconds nanos : Int) (hNeg : seconds < 0) :
    decodeTimestamp seconds nanos = none := by
  have hNotLe : ¬ (0 ≤ seconds) := by omega
  simp [decodeTimestamp, hNotLe]

/-- Any `seconds` above `253402300799` (including exact boundary `253402300800`) is rejected. -/
theorem decodeTimestamp_seconds_overflow (seconds nanos : Int)
    (hOver : 253402300799 < seconds) :
    decodeTimestamp seconds nanos = none := by
  have hNotLe : ¬ (seconds ≤ 253402300799) := by omega
  simp [decodeTimestamp, hNotLe]

/-- Any negative `nanos` (including exact boundary `-1`) is rejected by `decodeTimestamp`. -/
theorem decodeTimestamp_neg_nanos (seconds nanos : Int) (hNeg : nanos < 0) :
    decodeTimestamp seconds nanos = none := by
  have hNotLe : ¬ (0 ≤ nanos) := by omega
  simp [decodeTimestamp, hNotLe]

/-- Any `nanos ≥ 1000000000` (including exact boundary `1000000000`) is rejected. -/
theorem decodeTimestamp_nanos_overflow (seconds nanos : Int) (hOver : 1000000000 ≤ nanos) :
    decodeTimestamp seconds nanos = none := by
  have hNotLt : ¬ (nanos < 1000000000) := by omega
  simp [decodeTimestamp, hNotLt]

/-- Any sub-millisecond `nanos` off the `10^6` ns grid (`nanos % 1000000 ≠ 0`) is rejected. -/
theorem decodeTimestamp_off_grid (seconds nanos : Int) (hOff : nanos % 1000000 ≠ 0) :
    decodeTimestamp seconds nanos = none := by
  simp [decodeTimestamp, hOff]

/-- Every timestamp accepted by `decodeTimestamp` is bounded above by `maxTimestamp`. -/
theorem decodeTimestamp_le_maxTimestamp (seconds nanos : Int) (ms : Nat)
    (hOk : decodeTimestamp seconds nanos = some ms) :
    ms ≤ maxTimestamp := by
  unfold decodeTimestamp at hOk
  split at hOk
  · rename_i hCond
    cases hOk
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hCond
    obtain ⟨⟨⟨⟨hs0, hsMax⟩, hn0⟩, hnMax⟩, _⟩ := hCond
    unfold maxTimestamp
    omega
  · cases hOk

/-! ### `v3Fields` universal wrapper-presence theorems -/

/-- Completely absent v3 attributes emit no outer wrapper field (`[]`). -/
theorem v3Fields_empty (a : V3Attributes) (hExp : a.options.expiry = none)
    (hDet : a.details = []) (hPer : a.options.period = none) :
    v3Fields a = [] := by
  simp [v3Fields, hExp, hDet, hPer]

/-- Exact emptiness characterization of `v3Fields`. -/
theorem v3Fields_eq_nil_iff (a : V3Attributes) :
    v3Fields a = [] ↔
      a.options.expiry = none ∧ a.details = [] ∧ a.options.period = none := by
  rcases a with ⟨⟨exp, per⟩, det⟩
  cases exp <;> cases det <;> cases per <;> simp [v3Fields]

/-- Whenever any attribute is present (including explicit zero expiry or period), `v3Fields`
emits the exact single nested field 3 wrapping expiry, details and period. -/
theorem v3Fields_nonempty_exact (a : V3Attributes)
    (hAny : a.options.expiry.isSome = true ∨ a.details.isEmpty = false ∨
      a.options.period.isSome = true) :
    v3Fields a =
      [.message 3
        ((a.options.expiry.toList.map fun t => .message 1 (timestamp t)) ++
          a.details.map (.bytes 2) ++
          a.options.period.toList.map (fun p => .scalar 3 p.toNat))] := by
  have hCond :
      (a.options.expiry.isSome || !a.details.isEmpty || a.options.period.isSome) = true := by
    rcases hAny with h | h | h <;> simp [h]
  simp only [v3Fields, hCond, ↓reduceIte]

/-- A present `expiry` (including `some 0`) always emits field tag `[3]`. -/
theorem v3Fields_with_expiry_tag (t : Nat) (details : List Bytes) (period : Option UInt32) :
    (v3Fields ⟨⟨some t, period⟩, details⟩).map UPProtocol.Basics.Field.tag = [3] := by
  simp [v3Fields, UPProtocol.Basics.Field.tag]

/-- Any non-empty `details` list always emits field tag `[3]`. -/
theorem v3Fields_with_details_tag (o : Options) (d : Bytes) (ds : List Bytes) :
    (v3Fields ⟨o, d :: ds⟩).map UPProtocol.Basics.Field.tag = [3] := by
  simp [v3Fields, UPProtocol.Basics.Field.tag]

/-- A present `period` (including `some 0`) always emits field tag `[3]`. -/
theorem v3Fields_with_period_tag (expiry : Option Nat) (details : List Bytes) (p : UInt32) :
    (v3Fields ⟨⟨expiry, some p⟩, details⟩).map UPProtocol.Basics.Field.tag = [3] := by
  simp [v3Fields, UPProtocol.Basics.Field.tag]

/-- Version 3 nests the Subscribe status in field 1. Version 4 carries it as scalar field 2. -/
theorem statusField_versions (r : Relation) :
    statusField .v3 r = .message 1 [.scalar 1 (tag .v3 r)] ∧
      statusField .v4 r = .scalar 2 (tag .v4 r) :=
  ⟨rfl, rfl⟩

end UPProtocol.Execution.Subscription
