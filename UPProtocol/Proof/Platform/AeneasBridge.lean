import UPProtocol.Spec.Platform.Arch

/-!
# Width-parametric extraction lemmas

This bridge uses only Lean 4 and the platform arithmetic definitions. It has no
external dependencies. Each consumer repository instantiates the arithmetic
and list lemmas with `Aeneas.Std.UScalarTy.Usize.numBits` and `Aeneas.Std.Slice` in its
`proofs/` workspace.

Consumers rewrite scalar operations to their natural-number equations before applying
these lemmas. Width and configuration come from the extraction, never from the proof host.
-/
namespace UPProtocol.Proof.Platform.AeneasBridge

open UPProtocol.Platform

/-- Target-specific cardinality. -/
def size (w : WordWidth) : Nat := 2 ^ w.bits

/-- Largest value of an extracted unsigned index. -/
def maximum (w : WordWidth) : Nat := size w - 1

/-- The extracted bit count must actually agree with the installation. -/
def Matches (t : TargetParams) (numBits : Nat) : Prop := numBits = t.width.bits

/-- Translate the scalar maximum in a matching realization. -/
theorem usize_max_eq_of_matches (t : TargetParams) {bits : Nat} (h : Matches t bits) :
    2 ^ bits - 1 = t.addressMax := by rw [show bits = t.width.bits from h]; rfl

/-- Portable lower bound on the modulus. -/
theorem usize_size_ge (w : WordWidth) : 2 ^ 32 ≤ size w := by cases w <;> decide

/-- The maximum is one below the modulus. -/
theorem usize_max_eq (w : WordWidth) : maximum w + 1 = size w := by cases w <;> rfl

/-- Every supported index fits in a 64-bit scalar. -/
theorem usize_max_le (w : WordWidth) : maximum w ≤ 2 ^ 64 - 1 := by cases w <;> decide

/-- Translate a non-strict upper bound to the strict modulus bound. -/
theorem usize_lt (w : WordWidth) {n : Nat} (h : n ≤ maximum w) : n < size w := by
  rw [← usize_max_eq]
  exact Nat.lt_succ_of_le h

/-- Wrapping addition agrees with mathematical addition when the sum fits. -/
theorem usize_wadd (w : WordWidth) {a b : Nat} (h : a + b ≤ maximum w) :
    (a + b) % size w = a + b := Nat.mod_eq_of_lt (usize_lt w h)

/-- The increment in a bounded loop cannot wrap. -/
theorem usize_succ (w : WordWidth) {i n : Nat} (h : i < n) (hn : n ≤ maximum w) :
    (i + 1) % size w = i + 1 := usize_wadd w (Nat.le_trans h hn)

/-- Project the imported slice length invariant. -/
theorem slice_len_le_max (w : WordWidth) {α : Type} (s : List α) (h : s.length < size w) :
    s.length ≤ maximum w := by rw [← usize_max_eq] at h; exact Nat.le_of_lt_succ h

/-- A scalar cast to a sufficiently wide type preserves its value. -/
theorem cast_val_of_lt {x bits : Nat} (h : x < 2 ^ bits) : x % 2 ^ bits = x :=
  Nat.mod_eq_of_lt h

/-- Widening an index to 64 bits is exact. -/
theorem cast_u64_usize (w : WordWidth) {x : Nat} (h : x ≤ maximum w) :
    x % 2 ^ 64 = x := by
  have := Nat.le_trans h (usize_max_le w)
  exact cast_val_of_lt (by omega)

/-- Narrowing requires a bound for this particular target. -/
theorem cast_usize_le (w : WordWidth) {x n : Nat} (h : x ≤ n) (hn : n ≤ maximum w) :
    x % size w = x := Nat.mod_eq_of_lt (usize_lt w (Nat.le_trans h hn))

/-- The observation type includes refusals, history and output together. -/
def TierA {I O : Type} (spec : I → O) (accepts : I → Prop) (run : I → O) : Prop :=
  ∀ i, accepts i → run i = spec i

/-- Two realizations refining one specification agree on their shared inputs. -/
theorem tierA_equal {I O : Type} {spec a b : I → O} {pa pb : I → Prop}
    (ha : TierA spec pa a) (hb : TierA spec pb b) (i : I) (ia : pa i) (ib : pb i) :
    a i = b i := (ha i ia).trans (hb i ib).symm

/-- The represented input and the cfg-specific implementation are explicit. -/
structure TierB {I R O : Type} (t : TargetParams) (bits : Nat) (cfg : TargetParams)
    (repr : R → I → Prop) (run : R → O) (spec : TargetParams → I → O) : Prop where
  /-- Bit width observed in the extraction. -/
  width : Matches t bits
  /-- Full configuration linkage. -/
  config : cfg = t
  /-- At least one realizable input. -/
  inhabited : ∃ r i, repr r i
  /-- Actual implementation equation. -/
  refine : ∀ r i, repr r i → run r = spec cfg i

/-- Transport the extraction result to the installed target. -/
theorem tierB_result {I R O : Type} {t cfg : TargetParams} {bits : Nat}
    {repr : R → I → Prop} {run : R → O} {spec : TargetParams → I → O}
    (h : TierB t bits cfg repr run spec) (r : R) (i : I) (hi : repr r i) :
    run r = spec t i := (h.refine r i hi).trans (congrArg (fun x => spec x i) h.config)

/-- A fixed big-endian decode fits both supported widths. -/
theorem be_pair (w : WordWidth) (hi lo : Fin 256) :
    (hi.val * 256 + lo.val) % size w = hi.val * 256 + lo.val := by
  have := usize_size_ge w
  exact Nat.mod_eq_of_lt (by omega)

/-- Width mismatch is observable even when a particular input is small. -/
theorem mismatched_width (t : TargetParams) (h : t.width = .bits32) : ¬ Matches t 64 := by
  simp [Matches, h, WordWidth.bits]

/-- Non-vacuous width-independent bridge requiring an inhabited domain of accepted inputs. -/
structure TierATotal {I O : Type} (spec : I → O) (accepts : I → Prop) (run : I → O) : Prop where
  /-- At least one input is accepted, preventing vacuous refinement. -/
  inhabited : ∃ i, accepts i
  /-- Implementation agrees with specification on every accepted input. -/
  refine : ∀ i, accepts i → run i = spec i

/-- Every total `TierATotal` bridge projects to the backward-compatible `TierA` predicate. -/
theorem tierATotal_to_tierA {I O : Type} {spec run : I → O} {accepts : I → Prop}
    (h : TierATotal spec accepts run) : TierA spec accepts run := h.refine

/-- Two total width-independent realizations refining one specification agree on shared inputs. -/
theorem tierATotal_equal {I O : Type} {spec a b : I → O} {pa pb : I → Prop}
    (ha : TierATotal spec pa a) (hb : TierATotal spec pb b) (i : I) (ia : pa i) (ib : pb i) :
    a i = b i := tierA_equal ha.refine hb.refine i ia ib

/-- Non-vacuous target-linked bridge requiring domain totality: every abstract input in `dom`
admits a concrete representation `r`, preventing vacuous or cherry-picked `repr` relations. -/
structure TierBTotal {I R O : Type} (t : TargetParams) (bits : Nat) (cfg : TargetParams)
    (dom : I → Prop) (repr : R → I → Prop) (run : R → O)
    (spec : TargetParams → I → O) : Prop where
  /-- Bit width observed in the extraction. -/
  width : Matches t bits
  /-- Full configuration linkage. -/
  config : cfg = t
  /-- Domain is non-empty. -/
  inhabited : ∃ i, dom i
  /-- Every domain input has a concrete extraction representation. -/
  total : ∀ i, dom i → ∃ r, repr r i
  /-- Actual implementation equation over represented inputs. -/
  refine : ∀ r i, repr r i → run r = spec cfg i

/-- Every `TierBTotal` bridge projects to the backward-compatible `TierB` structure. -/
theorem tierBTotal_to_tierB {I R O : Type} {t cfg : TargetParams} {bits : Nat}
    {dom : I → Prop} {repr : R → I → Prop} {run : R → O} {spec : TargetParams → I → O}
    (h : TierBTotal t bits cfg dom repr run spec) : TierB t bits cfg repr run spec := by
  obtain ⟨i, hi⟩ := h.inhabited
  obtain ⟨r, hr⟩ := h.total i hi
  exact ⟨h.width, h.config, ⟨r, i, hr⟩, h.refine⟩

/-- Transport a `TierBTotal` result to the installed target for any input in `dom`. -/
theorem tierBTotal_result {I R O : Type} {t cfg : TargetParams} {bits : Nat}
    {dom : I → Prop} {repr : R → I → Prop} {run : R → O} {spec : TargetParams → I → O}
    (h : TierBTotal t bits cfg dom repr run spec) (i : I) (hi : dom i) :
    ∃ r, repr r i ∧ run r = spec t i := by
  obtain ⟨r, hr⟩ := h.total i hi
  exact ⟨r, hr, (h.refine r i hr).trans (congrArg (fun x => spec x i) h.config)⟩

/-- Wrapping subtraction agrees with mathematical subtraction when `b ≤ a` and `a ≤ maximum w`. -/
theorem usize_wsub (w : WordWidth) {a b : Nat} (hle : b ≤ a) (ha : a ≤ maximum w) :
    (a + size w - b) % size w = a - b := by
  have hlt : a - b < size w := Nat.lt_of_le_of_lt (Nat.sub_le a b) (usize_lt w ha)
  have heq : a + size w - b = (a - b) + size w := by omega
  rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]

/-- Wrapping subtraction wraps modulo `size w` when `a < b ≤ size w`. -/
theorem usize_wsub_wrap (w : WordWidth) {a b : Nat} (hlt : a < b) (hb : b ≤ size w) :
    (a + size w - b) % size w = size w - (b - a) := by
  have h1 : a + size w - b = size w - (b - a) := by omega
  rw [h1]
  exact Nat.mod_eq_of_lt (by omega)

/-- Checked unsigned addition succeeds iff the mathematical sum fits in `maximum w`. -/
def usizeCheckedAdd (w : WordWidth) (a b : Nat) : Option Nat :=
  if a + b ≤ maximum w then some (a + b) else none

/-- Checked unsigned subtraction succeeds iff `b ≤ a` and the difference fits in `maximum w`. -/
def usizeCheckedSub (w : WordWidth) (a b : Nat) : Option Nat :=
  if b ≤ a ∧ a - b ≤ maximum w then some (a - b) else none

/-- Checked unsigned addition returns `some (a + b)` when in range. -/
theorem usize_checked_add_some (w : WordWidth) {a b : Nat} (h : a + b ≤ maximum w) :
    usizeCheckedAdd w a b = some (a + b) := by
  simp [usizeCheckedAdd, h]

/-- Checked unsigned addition overflows (`none`) above `maximum w`. -/
theorem usize_checked_add_none (w : WordWidth) {a b : Nat} (h : maximum w < a + b) :
    usizeCheckedAdd w a b = none := by
  simp [usizeCheckedAdd, Nat.not_le.mpr h]

/-- Checked unsigned subtraction returns `some (a - b)` when `b ≤ a ≤ maximum w`. -/
theorem usize_checked_sub_some (w : WordWidth) {a b : Nat} (hle : b ≤ a) (ha : a ≤ maximum w) :
    usizeCheckedSub w a b = some (a - b) := by
  have hdiff : a - b ≤ maximum w := Nat.le_trans (Nat.sub_le a b) ha
  simp [usizeCheckedSub, hle, hdiff]

/-- Checked unsigned subtraction underflows (`none`) when `a < b`. -/
theorem usize_checked_sub_none (w : WordWidth) {a b : Nat} (hlt : a < b) :
    usizeCheckedSub w a b = none := by
  simp [usizeCheckedSub, Nat.not_le.mpr hlt]

/-- Two's-complement minimum value of a signed `isize` at target word width `w`. -/
def isizeMin (w : WordWidth) : Int := -(Int.ofNat (2 ^ (w.bits - 1)))

/-- Two's-complement maximum value of a signed `isize` at target word width `w`. -/
def isizeMax (w : WordWidth) : Int := Int.ofNat (2 ^ (w.bits - 1) - 1)

/-- Signed `isize` range predicate at word width `w`. -/
def isizeInRange (w : WordWidth) (x : Int) : Prop :=
  isizeMin w ≤ x ∧ x ≤ isizeMax w

/-- Signed `isize` maximum is strictly less than unsigned `usize` maximum. -/
theorem isize_max_lt_usize_max (w : WordWidth) :
    isizeMax w < Int.ofNat (maximum w) := by
  cases w <;> decide

/-- Signed `isize` range span equals `size w`. -/
theorem isize_span_eq_size (w : WordWidth) :
    isizeMax w - isizeMin w + 1 = Int.ofNat (size w) := by
  cases w <;> decide

/-- Any 32-bit signed `isize` value fits inside every supported target `isize` width. -/
theorem isize_32_fits_all (w : WordWidth) {x : Int} (h : isizeInRange .bits32 x) :
    isizeInRange w x := by
  cases w with
  | bits32 => exact h
  | bits64 =>
    obtain ⟨hlo, hhi⟩ := h
    have hmin : isizeMin .bits64 ≤ isizeMin .bits32 := by decide
    have hmax : isizeMax .bits32 ≤ isizeMax .bits64 := by decide
    exact ⟨Int.le_trans hmin hlo, Int.le_trans hhi hmax⟩

/-- Checked signed addition succeeds when the mathematical sum stays in `[isizeMin w, isizeMax w]`. -/
def isizeCheckedAdd (w : WordWidth) (a b : Int) : Option Int :=
  if isizeMin w ≤ a + b ∧ a + b ≤ isizeMax w then some (a + b) else none

/-- Checked signed addition returns `some (a + b)` when `a + b` is in range. -/
theorem isize_checked_add_some (w : WordWidth) {a b : Int} (h : isizeInRange w (a + b)) :
    isizeCheckedAdd w a b = some (a + b) := by
  simp [isizeCheckedAdd, h.1, h.2]

/-- Checked signed addition returns `none` when `a + b` falls outside `[isizeMin w, isizeMax w]`. -/
theorem isize_checked_add_none (w : WordWidth) {a b : Int} (h : ¬ isizeInRange w (a + b)) :
    isizeCheckedAdd w a b = none := by
  unfold isizeInRange at h
  simp [isizeCheckedAdd, h]

/-- Checked signed subtraction succeeds when the mathematical difference stays in range. -/
def isizeCheckedSub (w : WordWidth) (a b : Int) : Option Int :=
  if isizeMin w ≤ a - b ∧ a - b ≤ isizeMax w then some (a - b) else none

/-- Checked signed subtraction returns `some (a - b)` when `a - b` is in range. -/
theorem isize_checked_sub_some (w : WordWidth) {a b : Int} (h : isizeInRange w (a - b)) :
    isizeCheckedSub w a b = some (a - b) := by
  simp [isizeCheckedSub, h.1, h.2]

/-- Checked signed subtraction returns `none` when `a - b` falls outside `[isizeMin w, isizeMax w]`. -/
theorem isize_checked_sub_none (w : WordWidth) {a b : Int} (h : ¬ isizeInRange w (a - b)) :
    isizeCheckedSub w a b = none := by
  unfold isizeInRange at h
  simp [isizeCheckedSub, h]

/-- Typed arithmetic overflow/underflow error mirroring Aeneas scalar `Result.fail .integerOverflow`. -/
inductive ArithError where
  /-- Result exceeded the target scalar upper bound. -/
  | overflow
  /-- Result fell below the target scalar lower bound. -/
  | underflow
  deriving DecidableEq

/-- Fallible unsigned addition mirroring Aeneas `Usize` checked-overflow `Result` semantics. -/
def usizeAddResult (w : WordWidth) (a b : Nat) : Except ArithError Nat :=
  if a + b ≤ maximum w then .ok (a + b) else .error .overflow

/-- Fallible unsigned subtraction mirroring Aeneas `Usize` checked-underflow `Result` semantics. -/
def usizeSubResult (w : WordWidth) (a b : Nat) : Except ArithError Nat :=
  if b ≤ a then
    if a - b ≤ maximum w then .ok (a - b) else .error .overflow
  else .error .underflow

/-- Fallible signed addition mirroring Aeneas `Isize` checked-overflow `Result` semantics. -/
def isizeAddResult (w : WordWidth) (a b : Int) : Except ArithError Int :=
  if a + b < isizeMin w then .error .underflow
  else if isizeMax w < a + b then .error .overflow
  else .ok (a + b)

/-- Fallible signed subtraction mirroring Aeneas `Isize` checked-overflow `Result` semantics. -/
def isizeSubResult (w : WordWidth) (a b : Int) : Except ArithError Int :=
  if a - b < isizeMin w then .error .underflow
  else if isizeMax w < a - b then .error .overflow
  else .ok (a - b)

/-- `usizeAddResult` returns `.ok (a + b)` exactly when the sum fits in `maximum w`. -/
theorem usize_add_result_ok (w : WordWidth) {a b : Nat} (h : a + b ≤ maximum w) :
    usizeAddResult w a b = .ok (a + b) := by
  simp [usizeAddResult, h]

/-- `usizeAddResult` fails with `.overflow` above `maximum w`. -/
theorem usize_add_result_overflow (w : WordWidth) {a b : Nat} (h : maximum w < a + b) :
    usizeAddResult w a b = .error .overflow := by
  simp [usizeAddResult, Nat.not_le.mpr h]

/-- `usizeSubResult` returns `.ok (a - b)` when `b ≤ a ≤ maximum w`. -/
theorem usize_sub_result_ok (w : WordWidth) {a b : Nat} (hle : b ≤ a) (ha : a ≤ maximum w) :
    usizeSubResult w a b = .ok (a - b) := by
  have hdiff : a - b ≤ maximum w := Nat.le_trans (Nat.sub_le a b) ha
  simp [usizeSubResult, hle, hdiff]

/-- `usizeSubResult` fails with `.underflow` when `a < b`. -/
theorem usize_sub_result_underflow (w : WordWidth) {a b : Nat} (hlt : a < b) :
    usizeSubResult w a b = .error .underflow := by
  simp [usizeSubResult, Nat.not_le.mpr hlt]

/-- `isizeAddResult` returns `.ok (a + b)` whenever `a + b` lies in `[isizeMin w, isizeMax w]`. -/
theorem isize_add_result_ok (w : WordWidth) {a b : Int} (h : isizeInRange w (a + b)) :
    isizeAddResult w a b = .ok (a + b) := by
  simp [isizeAddResult, Int.not_lt.mpr h.1, Int.not_lt.mpr h.2]

/-- `isizeAddResult` fails with `.underflow` below `isizeMin w`. -/
theorem isize_add_result_underflow (w : WordWidth) {a b : Int} (h : a + b < isizeMin w) :
    isizeAddResult w a b = .error .underflow := by
  simp [isizeAddResult, h]

/-- `isizeAddResult` fails with `.overflow` above `isizeMax w`. -/
theorem isize_add_result_overflow (w : WordWidth) {a b : Int} (h : isizeMax w < a + b) :
    isizeAddResult w a b = .error .overflow := by
  have hmin : isizeMin w ≤ isizeMax w := by cases w <;> decide
  have hnot : ¬ (a + b < isizeMin w) := by omega
  simp [isizeAddResult, hnot, h]

/-- `isizeSubResult` returns `.ok (a - b)` whenever `a - b` lies in `[isizeMin w, isizeMax w]`. -/
theorem isize_sub_result_ok (w : WordWidth) {a b : Int} (h : isizeInRange w (a - b)) :
    isizeSubResult w a b = .ok (a - b) := by
  simp [isizeSubResult, Int.not_lt.mpr h.1, Int.not_lt.mpr h.2]

/-- `isizeSubResult` fails with `.underflow` below `isizeMin w`. -/
theorem isize_sub_result_underflow (w : WordWidth) {a b : Int} (h : a - b < isizeMin w) :
    isizeSubResult w a b = .error .underflow := by
  simp [isizeSubResult, h]

/-- `isizeSubResult` fails with `.overflow` above `isizeMax w`. -/
theorem isize_sub_result_overflow (w : WordWidth) {a b : Int} (h : isizeMax w < a - b) :
    isizeSubResult w a b = .error .overflow := by
  have hmin : isizeMin w ≤ isizeMax w := by cases w <;> decide
  have hnot : ¬ (a - b < isizeMin w) := by omega
  simp [isizeSubResult, hnot, h]

end UPProtocol.Proof.Platform.AeneasBridge
