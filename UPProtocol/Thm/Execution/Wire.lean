import UPProtocol.Spec.Execution.Wire

/-!
# Shared execution wire `RawCode.toUCode?` proofs

Universal boundary and round-trip characterizations for `RawCode.toUCode?`.

## Main theorems

* `RawCode.toUCode?_ofUCode`, `RawCode.toUCode?_neg`, `RawCode.toUCode?_gt_max`,
  `RawCode.toUCode?_nonneg`, `RawCode.toUCode?_boundaries`, `RawCode.toUCode?_eq_some_iff`.

## up-spec References

* `basics/uattributes.adoc`: `dsn~up-attributes-response-commstatus-unrecognized~1`
* `up-core-api/uprotocol/v1/ucode.proto`
-/

namespace UPProtocol.Execution

/-- Every canonical `UCode` (`0..16`) round-trips through `RawCode.ofUCode` and
`RawCode.toUCode?`. -/
theorem RawCode.toUCode?_ofUCode (c : UCode) :
    RawCode.toUCode? (RawCode.ofUCode c) = some c := by
  cases c <;> rfl

/-- Any negative signed 32-bit wire code (including exact boundary `-1`) yields `none`. -/
theorem RawCode.toUCode?_neg (c : RawCode) (hNeg : c.toInt < 0) :
    RawCode.toUCode? c = none := by
  have hNotLe : ¬ (0 ≤ c.toInt) := by omega
  simp [RawCode.toUCode?, hNotLe]

/-- Any wire code strictly above `16` (including exact boundary `17`) yields `none`. -/
theorem RawCode.toUCode?_gt_max (c : RawCode) (hGt : 16 < c.toInt) :
    RawCode.toUCode? c = none := by
  have hNonneg : 0 ≤ c.toInt := by omega
  have hNat : 17 ≤ c.toInt.toNat := by omega
  have hNone : UCode.ofNat? c.toInt.toNat = none := by
    match hk : c.toInt.toNat with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 => omega
    | k + 17 => rfl
  simp only [RawCode.toUCode?, hNonneg, ↓reduceIte, hNone]

/-- Every nonnegative wire code delegates directly to `UCode.ofNat? c.toInt.toNat`. -/
theorem RawCode.toUCode?_nonneg (c : RawCode) (hNonneg : 0 ≤ c.toInt) :
    RawCode.toUCode? c = UCode.ofNat? c.toInt.toNat := by
  simp only [RawCode.toUCode?, hNonneg, ↓reduceIte]

/-- Exact lower and upper boundary pairs (`-1` vs `0`, `16` vs `17`) for `RawCode.toUCode?`. -/
theorem RawCode.toUCode?_boundaries :
    RawCode.toUCode? (-1) = none ∧
    RawCode.toUCode? 0 = some .ok ∧
    RawCode.toUCode? 16 = some .unauthenticated ∧
    RawCode.toUCode? 17 = none :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Complete iff characterization: `RawCode.toUCode? c = some u` iff `c = RawCode.ofUCode u`. -/
theorem RawCode.toUCode?_eq_some_iff (c : RawCode) (u : UCode) :
    RawCode.toUCode? c = some u ↔ c = RawCode.ofUCode u := by
  constructor
  · intro h
    unfold RawCode.toUCode? at h
    split at h
    · rename_i hNonneg
      have hNat : c.toInt.toNat = u.toNat := by
        cases hu : u <;> (
          subst hu
          match hk : c.toInt.toNat with
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 =>
            rw [hk] at h
            simp [UCode.ofNat?] at h
            try rfl
          | k + 17 =>
            rw [hk] at h
            simp [UCode.ofNat?] at h)
      have hInt : c.toInt = (RawCode.ofUCode u).toInt := by
        have hEqNat : c.toInt = (c.toInt.toNat : Int) := by omega
        rw [hEqNat, hNat]
        cases u <;> rfl
      exact Int32.toInt_inj.mp hInt
    · cases h
  · intro h
    rw [h]
    exact RawCode.toUCode?_ofUCode u

/-- The `Uri` schema value carries the five `UUri` fields once each, in order. -/
theorem Uri.fields_tags (u : Uri) : u.fields.map UPProtocol.Basics.Field.tag = [1, 2, 3, 4, 5] :=
  rfl

/-- The `Status` schema value carries the code (field 1), then field 2 per present message and
field 3 per detail. -/
theorem Status.fields_tags (s : Status) :
    s.fields.map UPProtocol.Basics.Field.tag =
      1 :: (s.message.toList.map fun _ => 2) ++ s.details.map fun _ => 3 := by
  simp [Status.fields, UPProtocol.Basics.statusFields, UPProtocol.Basics.Field.tag,
    Function.comp_def]

end UPProtocol.Execution
