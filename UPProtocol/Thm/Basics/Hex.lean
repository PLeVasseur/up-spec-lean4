import UPProtocol.Spec.Basics.Hex

/-!
# Hexadecimal fields

## Main definitions
`digits` writes a fixed width. `short` selects the least URI width.

## Main theorems
`read_digits` and `short_minimal` establish the inverse and width bounds.

## up-spec References
basics/uri.adoc:309–331, `dsn~uri-path-leading-zeros~1`.
basics/uuid.adoc:119–129, `req~uuid-hex-and-dash-read~1`.
-/

namespace UPProtocol.Basics.Hex

/-- Each nibble survives either spelling and cannot introduce a field separator. -/
theorem digit_facts : ∀ (b : Bool) (x : Fin 16),
    value (digit b x) = x.val ∧ (digit b x).isHexDigit = true ∧
    digit b x ≠ '/' ∧ digit b x ≠ '-' := by decide

/-- Output has the chosen length, valid characters and no embedded separators. -/
theorem digits_shape (b : Bool) (w n : Nat) :
    (digits b w n).length = w ∧ (digits b w n).all Char.isHexDigit = true ∧
    '/' ∉ digits b w n ∧ '-' ∉ digits b w n := by
  induction w generalizing n with
  | zero => simp [digits]
  | succ w ih =>
    obtain ⟨hl, ha, hs, hd⟩ := ih (n / 16)
    obtain ⟨_, ok, ns, nd⟩ := digit_facts b (Fin.ofNat 16 n)
    simp [digits, hl, ha, hs, hd, ok, Ne.symm ns, Ne.symm nd]

/-- Positional evaluation inverts the writer on values fitting the chosen width. -/
theorem digits_value (b : Bool) (w n : Nat) (fits : n < 16 ^ w) :
    (digits b w n).foldl (fun a c => 16 * a + value c) 0 = n := by
  induction w generalizing n with
  | zero => simp [digits] at *; omega
  | succ w ih =>
    rw [Nat.pow_succ] at fits
    have small := (Nat.div_lt_iff_lt_mul (k := 16) (by decide)).mpr fits
    simp only [digits, List.foldl_append, ih _ small, List.foldl_cons, List.foldl_nil,
      (digit_facts b _).1, Fin.val_ofNat]
    omega

/-- Every nonempty, fitting output parses to its input. -/
theorem read_digits (b : Bool) (w n cap : Nat) (pos : 0 < w) (le : w ≤ cap)
    (fits : n < 16 ^ w) : read? cap (digits b w n) = some n := by
  obtain ⟨hl, ha, _⟩ := digits_shape b w n
  simp [read?, hl, ha, pos, le, digits_value b w n fits]

/-- The chosen width fits and removing one place would lose information, except at zero. -/
theorem short_minimal (n : Nat) (h : n < 65536) :
    0 < width n ∧ n < 16 ^ width n ∧ (width n = 1 ∨ 16 ^ (width n - 1) ≤ n) := by
  by_cases a : n < 16
  · simp [width, a]
  by_cases b : n < 256
  · simp [width, a, b]
    omega
  by_cases c : n < 4096
  · simp [width, a, b, c]
    omega
  simp [width, a, b, c, h]
  omega

end UPProtocol.Basics.Hex
