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

/-- Arithmetic proof template for the signed-object and address bounds. The
identity representation does not establish the correspondence of any extracted program. -/
theorem placement_realized (t : TargetParams) :
    TierB t t.width.bits t Eq
      (fun p : Nat × Nat => decide (0 < p.1 ∧ p.1 ≤ maximum t.width ∧
        p.2 ≤ 2 ^ (t.width.bits - 1) - 1 ∧ p.1 + p.2 ≤ size t.width))
      (fun target p => fitsObject target p.1 p.2) := by
  refine ⟨rfl, rfl, ⟨(1, 1), (1, 1), rfl⟩, ?_⟩
  intro r i h
  subst i
  rfl

/-- Width mismatch is observable even when a particular input is small. -/
theorem mismatched_width (t : TargetParams) (h : t.width = .bits32) : ¬ Matches t 64 := by
  simp [Matches, h, WordWidth.bits]

/-- The fixed-byte decoder refines one width-independent result at every width. -/
theorem decode_tierA (w : WordWidth) :
    TierA (fun p : Fin 256 × Fin 256 => p.1.val * 256 + p.2.val)
      (fun _ => True) (fun p => (p.1.val * 256 + p.2.val) % size w) :=
  fun p _ => be_pair w p.1 p.2

/-- A representation-sensitive consumer checks byte order before narrowing or placement. -/
inductive Refusal where
  /-- Foreign byte order. -/
  | order
  /-- Out-of-range address or length. -/
  | width
  /-- Signed object displacement or mapped range violation. -/
  | object
  /-- Unsupported or unsatisfied alignment. -/
  | alignment
  deriving DecidableEq

/-- Observable inputs to a layout-sensitive consumer. -/
structure Input where
  /-- Source order. -/
  endian : Endian
  /-- Mapped base. -/
  base : Nat
  /-- Single extent. -/
  bytes : Nat
  /-- Required alignment. -/
  align : Nat

/-- Capture first refusal with no lossy conversion. -/
def check (t : TargetParams) (i : Input) : Option Refusal :=
  if i.endian != t.endian then some .order
  else if t.addressMax < i.base ∨ t.addressMax < i.bytes then some .width
  else if !fitsObject t i.base i.bytes then some .object
  else if !isPow2 i.align || i.align > min t.routeAlignMax t.alignmentMax ||
      i.base % i.align != 0 then some .alignment
  else none

/-- Independent modulus form of the two unsigned narrowing checks. -/
def checkedRun (t : TargetParams) (i : Input) : Option Refusal :=
  if i.endian != t.endian then some .order
  else if size t.width ≤ max i.base i.bytes then some .width
  else if !fitsObject t i.base i.bytes then some .object
  else if !isPow2 i.align || i.align > min t.routeAlignMax t.alignmentMax ||
      i.base % i.align != 0 then some .alignment
  else none

/-- Both forms agree on every input, preserving the first refusal on both widths and orders. -/
theorem layout_tierB (t : TargetParams) :
    TierB t t.width.bits t Eq (checkedRun t) check := by
  refine ⟨rfl, rfl, ⟨⟨t.endian, 1, 1, 1⟩, _, rfl⟩, ?_⟩
  intro r i same
  subst i
  have cap : t.addressMax + 1 = size t.width := usize_max_eq t.width
  have eq : (size t.width ≤ max r.base r.bytes) ↔
      (t.addressMax < r.base ∨ t.addressMax < r.bytes) := by omega
  simp only [checkedRun, check, eq]

/-- A cast of the first value above the 32-bit range cannot be silently reused. -/
theorem width_control :
    (2 ^ 32) % size .bits32 = 0 ∧ (2 ^ 32) % size .bits64 = 2 ^ 32 := by decide

end UPProtocol.Proof.Platform.AeneasBridge
