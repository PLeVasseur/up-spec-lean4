import UPProtocol.Spec.Transport.Message

/-!
# Transport message parsing, priority, status and validation proofs

Universal boundary and behavioral characterizations for `parseHex`, `groups`, `literal`,
`priorityOfRaw?`, `Message.effectiveStatus`, `validate` and `validateWith`.

## Main theorems

* `parseHex_empty`, `parseHex_zero_width`, `parseHex_too_long`, `parseHex_invalid_char`,
  `parseHex_exact_width_some`, `parseHex_width_boundary`, `parseHex_single_digit`.
* `groups_empty`, `groups_hex_only`, `groups_ipv4_tail_allowed`, `groups_ipv4_tail_forbidden`,
  `groups_bad_segment_none`, `groups_ipv4_tail_bad_prefix_none`.
* `literal_double_colon_accept`, `literal_double_colon_reject`, `literal_full_eight`,
  `literal_full_non_eight`, `literal_multiple_double_colons`, `literal_ipvfuture_accept`,
  `literal_ipvfuture_reject_empty`, `literal_ipvfuture_reject_bad_version`,
  `literal_ipvfuture_reject_bad_rest`.
* `priorityOfRaw?_round_trip`, `priorityOfRaw?_table`, `priorityOfRaw?_neg_none`,
  `priorityOfRaw?_gt_seven_none`, `priorityOfRaw?_domain_iff`, `priorityOfRaw?_cases`,
  `priorityOfRaw?_injective`.
* `effectiveStatus_none`, `effectiveStatus_some_canonical`, `effectiveStatus_some_neg`,
  `effectiveStatus_some_gt_max`, `effectiveStatus_eq_some_iff`.
* `validate_of_valid`, `validate_of_invalid`, `validate_preserves_message`,
  `validate_eq_none_iff`, `validate_eq_validateWith_knownPrefix`.
* `validateWith_of_valid`, `validateWith_of_invalid`, `validateWith_preserves_message`,
  `validateWith_eq_none_iff`, `validateWith_trace_rejected`.

## up-spec References

* `basics/uattributes.adoc`
  * `def~umessage-send-validation-set~2`
  * `dsn~up-attributes-traceparent~3`
  * `dsn~up-attributes-request-priority~2`
* `basics/uri.adoc`
  * `dsn~uri-path-mapping~4`
-/

namespace UPProtocol.Transport

/-! ### `parseHex` universal bounds and boundary theorems -/

private theorem hexDigit_val_lt (c : Char) (h : hexDigit c = true) :
    (if c.isDigit then c.toNat - 48 else c.toLower.toNat - 87) < 16 := by
  simp only [hexDigit, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with hDig | ⟨hLo, hHi⟩
  · simp only [hDig, ↓reduceIte]
    simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at hDig
    have h1 : ('0').toNat ≤ c.toNat := hDig.1
    have h2 : c.toNat ≤ ('9').toNat := hDig.2
    change 48 ≤ c.toNat at h1
    change c.toNat ≤ 57 at h2
    omega
  · by_cases hDig : c.isDigit = true
    · simp only [hDig, ↓reduceIte]
      simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at hDig
      have h1 : ('0').toNat ≤ c.toNat := hDig.1
      have h2 : c.toNat ≤ ('9').toNat := hDig.2
      change 48 ≤ c.toNat at h1
      change c.toNat ≤ 57 at h2
      omega
    · simp only [hDig, Bool.false_eq_true, ↓reduceIte]
      simp only [decide_eq_true_eq] at hLo hHi
      have h1 : ('a').toNat ≤ c.toLower.toNat := hLo
      have h2 : c.toLower.toNat ≤ ('f').toNat := hHi
      change 97 ≤ c.toLower.toNat at h1
      change c.toLower.toNat ≤ 102 at h2
      omega

private theorem foldl_hex_lt (cs : List Char) (acc : Nat)
    (hAll : ∀ c ∈ cs, hexDigit c = true) :
    cs.foldl (fun n c =>
      n * 16 + if c.isDigit then c.toNat - 48 else c.toLower.toNat - 87) acc <
      (acc + 1) * 16 ^ cs.length := by
  induction cs generalizing acc with
  | nil => simp
  | cons c cs ih =>
    simp only [List.foldl_cons, List.length_cons]
    have hc : hexDigit c = true := hAll c (by simp)
    have hlt : (if c.isDigit then c.toNat - 48 else c.toLower.toNat - 87) < 16 :=
      hexDigit_val_lt c hc
    have hRest : ∀ x ∈ cs, hexDigit x = true := fun x hx => hAll x (by simp [hx])
    have hStep := ih (acc * 16 + if c.isDigit then c.toNat - 48 else c.toLower.toNat - 87) hRest
    have hBase : acc * 16 + (if c.isDigit then c.toNat - 48 else c.toLower.toNat - 87) + 1 ≤
        (acc + 1) * 16 := by omega
    have hPow : (acc * 16 + (if c.isDigit then c.toNat - 48 else c.toLower.toNat - 87) + 1) *
        16 ^ cs.length ≤ ((acc + 1) * 16) * 16 ^ cs.length :=
      Nat.mul_le_mul_right _ hBase
    have hEq : ((acc + 1) * 16) * 16 ^ cs.length = (acc + 1) * 16 ^ (cs.length + 1) := by
      rw [Nat.pow_succ', Nat.mul_assoc]
    omega

/-- An empty string is always rejected by `parseHex`, for every width limit. -/
theorem parseHex_empty (width : Nat) : parseHex width "" = none := by
  simp [parseHex]

/-- Width zero rejects every string (either empty or exceeding width `0`). -/
theorem parseHex_zero_width (s : String) : parseHex 0 s = none := by
  unfold parseHex
  by_cases hEmpty : s.isEmpty = true
  · simp [hEmpty]
  · have hPos : 0 < s.length := by
      cases hList : s.toList with
      | nil =>
        have : s = "" := by
          have := congrArg String.ofList hList
          simpa using this
        simp [this] at hEmpty
      | cons c cs =>
        have hLen : s.toList.length = s.length := String.length_toList
        rw [← hLen, hList]
        simp
    simp [hPos]

/-- Any string strictly longer than `width` (including `s.length = width + 1`) is rejected. -/
theorem parseHex_too_long (width : Nat) (s : String) (hOver : width < s.length) :
    parseHex width s = none := by
  simp [parseHex, hOver]

/-- Any string containing a non-hex character is rejected by `parseHex`. -/
theorem parseHex_invalid_char (width : Nat) (s : String) (c : Char)
    (hMem : c ∈ s.toList) (hBad : hexDigit c = false) :
    parseHex width s = none := by
  have hAll : s.toList.all hexDigit = false := by
    rw [List.all_eq_false]
    exact ⟨c, hMem, by simp [hBad]⟩
  simp [parseHex, hAll]

/-- Every non-empty all-hex string of length at most `width` (including exact equality
`s.length = width`) parses to a value strictly below `16 ^ s.length`. -/
theorem parseHex_exact_width_some (width : Nat) (s : String) (hNe : s ≠ "")
    (hLe : s.length ≤ width) (hAll : ∀ c ∈ s.toList, hexDigit c = true) :
    ∃ n, parseHex width s = some n ∧ n < 16 ^ s.length := by
  have hNotEmpty : s.isEmpty = false := by
    cases h : s.isEmpty with
    | false => rfl
    | true =>
      have : s = "" := by simpa [String.isEmpty] using h
      exact absurd this hNe
  have hAllB : s.toList.all hexDigit = true := List.all_eq_true.mpr hAll
  have hNotGt : ¬ (width < s.length) := Nat.not_lt.mpr hLe
  refine ⟨s.toList.foldl (fun n c =>
      n * 16 + if c.isDigit then c.toNat - 48 else c.toLower.toNat - 87) 0, ?_, ?_⟩
  · simp [parseHex, hNotEmpty, hNotGt, hAllB]
  · have hBound := foldl_hex_lt s.toList 0 hAll
    have hLen : s.toList.length = s.length := String.length_toList
    simpa [hLen] using hBound

/-- Exact boundary tightness for `parseHex`: every valid non-empty hex string is accepted at
width `s.length` and rejected at width `s.length - 1`. -/
theorem parseHex_width_boundary (s : String) (hNe : s ≠ "")
    (hAll : ∀ c ∈ s.toList, hexDigit c = true) :
    (∃ n, parseHex s.length s = some n) ∧ parseHex (s.length - 1) s = none := by
  obtain ⟨n, hn, _⟩ := parseHex_exact_width_some s.length s hNe (Nat.le_refl _) hAll
  refine ⟨⟨n, hn⟩, ?_⟩
  have hPos : 0 < s.length := by
    cases hList : s.toList with
    | nil =>
      have : s = "" := by
        have := congrArg String.ofList hList
        simpa using this
      exact absurd this hNe
    | cons _ _ =>
      have hLen : s.toList.length = s.length := String.length_toList
      rw [← hLen, hList]
      simp
  exact parseHex_too_long (s.length - 1) s (by omega)

/-- Exact single-digit evaluation of `parseHex` at any positive width `width ≥ 1`. -/
theorem parseHex_single_digit (width : Nat) (c : Char) (hW : 1 ≤ width)
    (hHex : hexDigit c = true) :
    parseHex width (String.ofList [c]) =
      some (if c.isDigit then c.toNat - 48 else c.toLower.toNat - 87) := by
  have hNe0 : width ≠ 0 := by omega
  simp [parseHex, hHex, hNe0]

/-! ### `groups` universal branch and tail theorems -/

/-- Empty half before or after `::` contributes zero IPv6 groups regardless of `tailAllowed`. -/
theorem groups_empty (tailAllowed : Bool) : groups "" tailAllowed = some 0 := by
  simp [groups]

/-- Pure hex segments (when IPv4 tail is disallowed or absent) count exact segment length. -/
theorem groups_hex_only (s : String) (tailAllowed : Bool) (xs : List String)
    (hNe : s.isEmpty = false) (hSplit : s.splitOn ":" = xs)
    (hNoTail : tailAllowed = false ∨ ipv4Tail (xs.getLast?.getD "") = false)
    (hAll : ∀ p ∈ xs, (parseHex 4 p).isSome = true) :
    groups s tailAllowed = some xs.length := by
  have hTail : (tailAllowed && ipv4Tail (xs.getLast?.getD "")) = false := by
    rcases hNoTail with h | h <;> simp [h]
  have hAllB : xs.all (fun p => (parseHex 4 p).isSome) = true := List.all_eq_true.mpr hAll
  simp [groups, hNe, hSplit, hTail, hAllB, guard]

/-- When `tailAllowed = true` and the final segment is a valid IPv4 tail with valid 4-hex prefix
segments, `groups` counts `xs.length + 1` (two 16-bit groups for the IPv4 tail). -/
theorem groups_ipv4_tail_allowed (s : String) (xs : List String)
    (hNe : s.isEmpty = false) (hSplit : s.splitOn ":" = xs)
    (hTail : ipv4Tail (xs.getLast?.getD "") = true)
    (hPrefix : ∀ p ∈ xs.dropLast, (parseHex 4 p).isSome = true) :
    groups s true = some (xs.length + 1) := by
  have hAllB : xs.dropLast.all (fun p => (parseHex 4 p).isSome) = true :=
    List.all_eq_true.mpr hPrefix
  simp [groups, hNe, hSplit, hTail, hAllB, guard]

/-- When `tailAllowed = false`, an IPv4-tail segment fails 4-hex parsing and `groups` returns
`none`. -/
theorem groups_ipv4_tail_forbidden (s : String) (xs : List String) (last : String)
    (hNe : s.isEmpty = false) (hSplit : s.splitOn ":" = xs)
    (hLast : xs.getLast? = some last) (hBad : parseHex 4 last = none) :
    groups s false = none := by
  have hMem : last ∈ xs := List.mem_of_getLast? hLast
  have hAllFalse : xs.all (fun p => (parseHex 4 p).isSome) = false := by
    rw [List.all_eq_false]
    exact ⟨last, hMem, by simp [hBad]⟩
  simp [groups, hNe, hSplit, hAllFalse, guard]

/-- Any non-hex segment in a non-IPv4-tail group sequence causes `groups` to return `none`. -/
theorem groups_bad_segment_none (s : String) (tailAllowed : Bool) (xs : List String)
    (p : String) (hNe : s.isEmpty = false) (hSplit : s.splitOn ":" = xs)
    (hNoTail : tailAllowed = false ∨ ipv4Tail (xs.getLast?.getD "") = false)
    (hMem : p ∈ xs) (hBad : parseHex 4 p = none) :
    groups s tailAllowed = none := by
  have hTail : (tailAllowed && ipv4Tail (xs.getLast?.getD "")) = false := by
    rcases hNoTail with h | h <;> simp [h]
  have hAllFalse : xs.all (fun q => (parseHex 4 q).isSome) = false := by
    rw [List.all_eq_false]
    exact ⟨p, hMem, by simp [hBad]⟩
  simp [groups, hNe, hSplit, hTail, hAllFalse, guard]

/-- With `tailAllowed = true` and a valid IPv4 tail, any bad prefix segment before the tail
causes `groups` to return `none`. -/
theorem groups_ipv4_tail_bad_prefix_none (s : String) (xs : List String) (p : String)
    (hNe : s.isEmpty = false) (hSplit : s.splitOn ":" = xs)
    (hTail : ipv4Tail (xs.getLast?.getD "") = true)
    (hMem : p ∈ xs.dropLast) (hBad : parseHex 4 p = none) :
    groups s true = none := by
  have hAllFalse : xs.dropLast.all (fun q => (parseHex 4 q).isSome) = false := by
    rw [List.all_eq_false]
    exact ⟨p, hMem, by simp [hBad]⟩
  simp [groups, hNe, hSplit, hTail, hAllFalse, guard]

/-! ### `literal` both-polarity and exact `a + b < 8` boundary theorems -/

/-- A compressed IPv6 literal (`l :: r`) is accepted whenever `a + b < 8` (including the exact
upper acceptance boundary `a + b = 7`). -/
theorem literal_double_colon_accept (s l r : String) (a b : Nat)
    (hNotV : s.toLower.startsWith "v" = false) (hSplit : s.splitOn "::" = [l, r])
    (hL : groups l false = some a) (hR : groups r true = some b) (hLt : a + b < 8) :
    literal s = true := by
  simp [literal, hNotV, hSplit, hL, hR, hLt]

/-- A compressed IPv6 literal (`l :: r`) is rejected whenever `8 ≤ a + b` (including the exact
rejection boundary `a + b = 8`). -/
theorem literal_double_colon_reject (s l r : String) (a b : Nat)
    (hNotV : s.toLower.startsWith "v" = false) (hSplit : s.splitOn "::" = [l, r])
    (hL : groups l false = some a) (hR : groups r true = some b) (hGe : 8 ≤ a + b) :
    literal s = false := by
  simp [literal, hNotV, hSplit, hL, hR, Nat.not_lt.mpr hGe]

/-- An uncompressed IPv6 literal with no `::` is accepted iff `groups` yields exactly `8`. -/
theorem literal_full_eight (s : String) (hNotV : s.toLower.startsWith "v" = false)
    (hSplit : s.splitOn "::" = [s]) (hG : groups s true = some 8) :
    literal s = true := by
  simp [literal, hNotV, hSplit, hG]

/-- An uncompressed IPv6 literal whose group count differs from `8` (including `7` and `9`) is
rejected. -/
theorem literal_full_non_eight (s : String) (n : Nat)
    (hNotV : s.toLower.startsWith "v" = false) (hSplit : s.splitOn "::" = [s])
    (hG : groups s true = some n) (hNe : n ≠ 8) :
    literal s = false := by
  simp [literal, hNotV, hSplit, hG, hNe]

/-- Any IPv6 literal containing two or more `::` runs is rejected. -/
theorem literal_multiple_double_colons (s a b c : String) (rest : List String)
    (hNotV : s.toLower.startsWith "v" = false)
    (hSplit : s.splitOn "::" = a :: b :: c :: rest) :
    literal s = false := by
  simp [literal, hNotV, hSplit]

/-- An IPvFuture literal with non-empty hex version and valid body is accepted. -/
theorem literal_ipvfuture_accept (s : String)
    (hStart : s.toLower.startsWith "v" = true)
    (hVNe : ((s.drop 1).toString.takeWhile (· != '.')).isEmpty = false)
    (hVHex : ((s.drop 1).toString.takeWhile (· != '.')).toString.toList.all hexDigit = true)
    (hRNe :
      (s.drop (((s.drop 1).toString.takeWhile (· != '.')).toString.length + 2)).toString.isEmpty =
        false)
    (hRCh :
      (s.drop (((s.drop 1).toString.takeWhile (· != '.')).toString.length + 2)).toString.toList.all
        (fun c => c.isAlphanum || "-._~!$&'()*+,;=:".contains c) = true) :
    literal s = true := by
  simp only [literal, hStart, ↓reduceIte, hVNe, hVHex, hRNe, hRCh, Bool.not_false, Bool.and_self]

/-- An IPvFuture literal whose version or body slice is empty is rejected. -/
theorem literal_ipvfuture_reject_empty (s : String)
    (hStart : s.toLower.startsWith "v" = true)
    (hEmpty : ((s.drop 1).toString.takeWhile (· != '.')).isEmpty = true ∨
      (s.drop (((s.drop 1).toString.takeWhile (· != '.')).toString.length + 2)).toString.isEmpty =
        true) :
    literal s = false := by
  rcases hEmpty with h | h
  · simp only [literal, hStart, ↓reduceIte, h, Bool.not_true, Bool.false_and]
  · simp only [literal, hStart, ↓reduceIte, h, Bool.not_true, Bool.and_false, Bool.false_and]

/-- An IPvFuture literal whose version prefix contains a non-hex character is rejected. -/
theorem literal_ipvfuture_reject_bad_version (s : String)
    (hStart : s.toLower.startsWith "v" = true)
    (hBad : ((s.drop 1).toString.takeWhile (· != '.')).toString.toList.all hexDigit = false) :
    literal s = false := by
  simp only [literal, hStart, ↓reduceIte, hBad, Bool.and_false, Bool.false_and]

/-- An IPvFuture literal whose body contains a disallowed character is rejected. -/
theorem literal_ipvfuture_reject_bad_rest (s : String)
    (hStart : s.toLower.startsWith "v" = true)
    (hBad :
      (s.drop (((s.drop 1).toString.takeWhile (· != '.')).toString.length + 2)).toString.toList.all
        (fun c => c.isAlphanum || "-._~!$&'()*+,;=:".contains c) = false) :
    literal s = false := by
  simp only [literal, hStart, ↓reduceIte, hBad, Bool.and_false]

/-! ### `priorityOfRaw?` complete 8-constructor and boundary theorems -/

/-- Exact constructor table pinning all eight `UPriority` tags (`0..7`). -/
theorem priorityOfRaw?_table :
    priorityOfRaw? 0 = some .unspecified ∧
    priorityOfRaw? 1 = some .cs0 ∧
    priorityOfRaw? 2 = some .cs1 ∧
    priorityOfRaw? 3 = some .cs2 ∧
    priorityOfRaw? 4 = some .cs3 ∧
    priorityOfRaw? 5 = some .cs4 ∧
    priorityOfRaw? 6 = some .cs5 ∧
    priorityOfRaw? 7 = some .cs6 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Every `UPriority` round-trips through its numeric rank via `priorityOfRaw?`. -/
theorem priorityOfRaw?_round_trip (p : UPriority) :
    priorityOfRaw? (Int32.ofNat p.rank) = some p := by
  cases p <;> rfl

/-- Any negative raw priority (including exact boundary `-1`) is rejected by `priorityOfRaw?`. -/
theorem priorityOfRaw?_neg_none (n : Int32) (hNeg : n.toInt < 0) :
    priorityOfRaw? n = none := by
  have h0 : n ≠ 0 := fun h => by subst h; simp at hNeg
  have h1 : n ≠ 1 := fun h => by subst h; simp at hNeg
  have h2 : n ≠ 2 := fun h => by subst h; simp at hNeg
  have h3 : n ≠ 3 := fun h => by subst h; simp at hNeg
  have h4 : n ≠ 4 := fun h => by subst h; simp at hNeg
  have h5 : n ≠ 5 := fun h => by subst h; simp at hNeg
  have h6 : n ≠ 6 := fun h => by subst h; simp at hNeg
  have h7 : n ≠ 7 := fun h => by subst h; simp at hNeg
  simp [priorityOfRaw?, h0, h1, h2, h3, h4, h5, h6, h7]

/-- Any raw priority strictly above `7` (including exact boundary `8`) is rejected. -/
theorem priorityOfRaw?_gt_seven_none (n : Int32) (hGt : 7 < n.toInt) :
    priorityOfRaw? n = none := by
  have h0 : n ≠ 0 := fun h => by subst h; simp at hGt
  have h1 : n ≠ 1 := fun h => by subst h; simp at hGt
  have h2 : n ≠ 2 := fun h => by subst h; simp at hGt
  have h3 : n ≠ 3 := fun h => by subst h; simp at hGt
  have h4 : n ≠ 4 := fun h => by subst h; simp at hGt
  have h5 : n ≠ 5 := fun h => by subst h; simp at hGt
  have h6 : n ≠ 6 := fun h => by subst h; simp at hGt
  have h7 : n ≠ 7 := fun h => by subst h; simp at hGt
  simp [priorityOfRaw?, h0, h1, h2, h3, h4, h5, h6, h7]

/-- Inverse characterization: every successful `priorityOfRaw? n = some p` is one of the eight
exact `(n, p)` pairs. -/
theorem priorityOfRaw?_cases (n : Int32) (p : UPriority) (h : priorityOfRaw? n = some p) :
    (n = 0 ∧ p = .unspecified) ∨ (n = 1 ∧ p = .cs0) ∨ (n = 2 ∧ p = .cs1) ∨
    (n = 3 ∧ p = .cs2) ∨ (n = 4 ∧ p = .cs3) ∨ (n = 5 ∧ p = .cs4) ∨
    (n = 6 ∧ p = .cs5) ∨ (n = 7 ∧ p = .cs6) := by
  unfold priorityOfRaw? at h
  split at h; · cases h; exact Or.inl ⟨‹_›, rfl⟩
  split at h; · cases h; exact Or.inr (Or.inl ⟨‹_›, rfl⟩)
  split at h; · cases h; exact Or.inr (Or.inr (Or.inl ⟨‹_›, rfl⟩))
  split at h; · cases h; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨‹_›, rfl⟩)))
  split at h; · cases h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨‹_›, rfl⟩))))
  split at h; · cases h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨‹_›, rfl⟩)))))
  split at h
  · cases h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨‹_›, rfl⟩))))))
  split at h
  · cases h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨‹_›, rfl⟩))))))
  · cases h

/-- Exact domain characterization of `priorityOfRaw?`: succeeds iff `0 ≤ n.toInt ≤ 7`. -/
theorem priorityOfRaw?_domain_iff (n : Int32) :
    (∃ p, priorityOfRaw? n = some p) ↔ (0 ≤ n.toInt ∧ n.toInt ≤ 7) := by
  constructor
  · rintro ⟨p, hp⟩
    rcases priorityOfRaw?_cases n p hp with
      ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
      ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  · rintro ⟨hLo, hHi⟩
    have hEq : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by
      have : n.toInt = 0 ∨ n.toInt = 1 ∨ n.toInt = 2 ∨ n.toInt = 3 ∨
          n.toInt = 4 ∨ n.toInt = 5 ∨ n.toInt = 6 ∨ n.toInt = 7 := by omega
      rcases this with h | h | h | h | h | h | h | h
      · left; exact Int32.toInt_inj.mp h
      · right; left; exact Int32.toInt_inj.mp h
      · right; right; left; exact Int32.toInt_inj.mp h
      · right; right; right; left; exact Int32.toInt_inj.mp h
      · right; right; right; right; left; exact Int32.toInt_inj.mp h
      · right; right; right; right; right; left; exact Int32.toInt_inj.mp h
      · right; right; right; right; right; right; left; exact Int32.toInt_inj.mp h
      · right; right; right; right; right; right; right; exact Int32.toInt_inj.mp h
    rcases hEq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨.unspecified, rfl⟩
    · exact ⟨.cs0, rfl⟩
    · exact ⟨.cs1, rfl⟩
    · exact ⟨.cs2, rfl⟩
    · exact ⟨.cs3, rfl⟩
    · exact ⟨.cs4, rfl⟩
    · exact ⟨.cs5, rfl⟩
    · exact ⟨.cs6, rfl⟩

/-- `priorityOfRaw?` is injective on its accepted domain. -/
theorem priorityOfRaw?_injective (a b : Int32) (p : UPriority)
    (ha : priorityOfRaw? a = some p) (hb : priorityOfRaw? b = some p) : a = b := by
  rcases priorityOfRaw?_cases a p ha with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases priorityOfRaw?_cases b _ hb with
    ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
    ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
  first | rfl | cases h

/-! ### `Message.effectiveStatus` universal theorems -/

/-- Absent wire status defaults to `some .ok`. -/
theorem effectiveStatus_none (m : Message) (h : m.status = none) :
    Message.effectiveStatus m = some .ok := by
  simp [Message.effectiveStatus, h]

/-- Any canonical `UCode` encoded via `statusOfCode` recovers that exact code. -/
theorem effectiveStatus_some_canonical (m : Message) (c : UCode)
    (h : m.status = some (statusOfCode c)) :
    Message.effectiveStatus m = some c := by
  simp only [Message.effectiveStatus, h]
  cases c <;> rfl

/-- Any present negative status integer (including `-1`) yields `none`. -/
theorem effectiveStatus_some_neg (m : Message) (n : Int32)
    (h : m.status = some n) (hNeg : n < 0) :
    Message.effectiveStatus m = none := by
  simp [Message.effectiveStatus, h, codeOfStatus, hNeg]

/-- Any present status integer `≥ 17` (including exact boundary `17`) yields `none`. -/
theorem effectiveStatus_some_gt_max (m : Message) (n : Int32)
    (h : m.status = some n) (hGe : 17 ≤ n.toInt) :
    Message.effectiveStatus m = none := by
  have hNotNeg : ¬ (n < 0) := by
    intro hlt
    have hInt : n.toInt < (0 : Int32).toInt := Int32.lt_iff_toInt_lt.mp hlt
    simp only [Int32.toInt_zero] at hInt
    omega
  have hNat : 17 ≤ n.toInt.toNat := by omega
  have hNone : UCode.ofNat? n.toInt.toNat = none := by
    match hk : n.toInt.toNat with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 => omega
    | k + 17 => rfl
  simp only [Message.effectiveStatus, h, codeOfStatus, hNotNeg, ↓reduceIte, hNone]

/-- Exact characterization of `Message.effectiveStatus`. -/
theorem effectiveStatus_eq_some_iff (m : Message) (c : UCode) :
    Message.effectiveStatus m = some c ↔
      (m.status = none ∧ c = .ok) ∨ ∃ n, m.status = some n ∧ codeOfStatus n = some c := by
  cases hs : m.status with
  | none =>
    simp [Message.effectiveStatus, hs, eq_comm]
  | some n =>
    simp [Message.effectiveStatus, hs]

/-! ### `validate` and `validateWith` universal theorems -/

/-- `validate` wraps any valid message verbatim without coercion or rewriting. -/
theorem validate_of_valid (m : Message) (h : m.valid = true) :
    validate m = some ⟨m, h⟩ := by
  simp [validate, h]

/-- `validate` rejects any invalid message with `none`. -/
theorem validate_of_invalid (m : Message) (h : m.valid = false) :
    validate m = none := by
  simp [validate, h]

/-- Any proof-carrying `ValidMessage` returned by `validate` preserves the exact input message. -/
theorem validate_preserves_message (m : Message) (vm : ValidMessage)
    (h : validate m = some vm) : vm.val = m ∧ m.valid = true := by
  unfold validate at h
  split at h
  · cases h; exact ⟨rfl, ‹_›⟩
  · cases h

/-- Exact rejection characterization of `validate`. -/
theorem validate_eq_none_iff (m : Message) :
    validate m = none ↔ m.valid = false := by
  unfold validate
  split
  · rename_i hv; simp [hv]
  · rename_i hnv; simp [Bool.eq_false_iff.mpr hnv]

/-- `validate` agrees on message payload with `validateWith` under `knownPrefixPolicy`. -/
theorem validate_eq_validateWith_knownPrefix (m : Message) :
    (validate m).map Subtype.val =
      (validateWith UPProtocol.Basics.knownPrefixPolicy m).map Subtype.val := by
  have hEq : m.valid = m.validWith UPProtocol.Basics.knownPrefixPolicy := rfl
  unfold validate validateWith
  by_cases hv : m.valid = true
  · have hv' : m.validWith UPProtocol.Basics.knownPrefixPolicy = true := hEq ▸ hv
    simp [hv, hv']
  · have hv' : m.validWith UPProtocol.Basics.knownPrefixPolicy ≠ true := fun h => hv (hEq.symm ▸ h)
    simp [hv, hv']

/-- `validateWith` wraps any message valid under `policy` verbatim without rewriting. -/
theorem validateWith_of_valid (policy : UPProtocol.Basics.TraceExtensionPolicy)
    (m : Message) (h : m.validWith policy = true) :
    validateWith policy m = some ⟨m, h⟩ := by
  simp [validateWith, h]

/-- `validateWith` rejects any message failing `m.validWith policy` with `none`. -/
theorem validateWith_of_invalid (policy : UPProtocol.Basics.TraceExtensionPolicy)
    (m : Message) (h : m.validWith policy = false) :
    validateWith policy m = none := by
  simp [validateWith, h]

/-- Any proof-carrying result of `validateWith` preserves the exact input message and validity. -/
theorem validateWith_preserves_message (policy : UPProtocol.Basics.TraceExtensionPolicy)
    (m : Message) (vm : { x : Message // x.validWith policy = true })
    (h : validateWith policy m = some vm) :
    vm.val = m ∧ m.validWith policy = true := by
  unfold validateWith at h
  split at h
  · cases h; exact ⟨rfl, ‹_›⟩
  · cases h

/-- Exact rejection characterization of `validateWith`. -/
theorem validateWith_eq_none_iff (policy : UPProtocol.Basics.TraceExtensionPolicy)
    (m : Message) :
    validateWith policy m = none ↔ m.validWith policy = false := by
  unfold validateWith
  split
  · rename_i hv; simp [hv]
  · rename_i hnv; simp [Bool.eq_false_iff.mpr hnv]

/-- A traceparent rejected by `traceValidWith policy` causes `validateWith policy` to return
`none`. -/
theorem validateWith_trace_rejected (policy : UPProtocol.Basics.TraceExtensionPolicy)
    (m : Message) (t : String) (ht : m.trace = some t)
    (hBad : traceValidWith policy t = false) :
    validateWith policy m = none := by
  have hInv : m.validWith policy = false := by
    simp [Message.validWith, ht, hBad]
  exact validateWith_of_invalid policy m hInv

end UPProtocol.Transport
