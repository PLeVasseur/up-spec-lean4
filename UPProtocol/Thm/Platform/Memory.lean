import UPProtocol.Spec.Platform.Memory

/-! # Custody and transport projections -/
namespace UPProtocol.Platform

/-- A PROT_READ pin cannot authorize a wipe. -/
theorem rx_no_wipe (r : Region) (hr : r.permission = .rx) : ¬ ReaderMayWrite r := by
  simp [ReaderMayWrite, hr]

/-- Absolute backing offsets make separation symmetric across aliases. -/
theorem lines_symmetric (a b : Region) (n : Nat) (h : lineDisjoint a b n) :
    lineDisjoint b a n := by
  unfold lineDisjoint at *
  exact ⟨h.1, h.2.elim (fun ne => Or.inl (Ne.symm ne)) fun rest =>
    Or.inr (by rcases rest with a0 | b0 | ab | ba <;> simp [*])⟩

/-- Every indexed extent fits the arena by the checked stride product. -/
theorem slot_bounded (t : TargetParams) (r : Region) (n line grant i : Nat)
    (h : placed t r n line grant = true) (hi : i < r.slots) :
    i * r.stride + n ≤ r.bytes := by
  simp only [placed, Bool.and_eq_true, decide_eq_true_eq] at h
  have p := Nat.mul_le_mul_right r.stride hi
  rw [Nat.succ_mul] at p
  exact Nat.le_trans (Nat.add_le_add_left h.2.2.2.1 _) (Nat.le_trans p h.2.2.2.2.1)

/-- A live reader excludes reclamation even if another participant reports a return. -/
theorem noReclaimWhileReading (l : LeaseFacts) (hr : 0 < l.readers) :
    reclaimable l = false := by simp [reclaimable, Nat.ne_of_gt hr]

/-- A stable image excludes concurrent writers and device grants. -/
theorem exclusive_read (r : Region) (l : LeaseFacts) (slot n : Nat)
    (h : stableView r l slot n = true) :
    l.writers = 0 ∧ l.devices = 0 ∧ n ≤ l.initialized := by
  simp only [stableView, decide_eq_true_eq] at h
  obtain ⟨_, _, _, _, _, _, _, bound, _, _, _, _, _, w, d⟩ := h
  exact ⟨w, d, by omega⟩

/-- Every byte of the selected interval belongs to this grant's initialized prefix. -/
theorem initialized_slot (r : Region) (l : LeaseFacts) (slot n : Nat)
    (h : stableView r l slot n = true) :
    l.backing = r.backing ∧ l.mapping = r.mapping ∧ l.generation = r.generation ∧
    l.slot = slot ∧ slot < r.slots ∧ slot * r.stride + n ≤ l.initialized ∧
    l.initialized ≤ r.bytes ∧ ∀ i < n, slot * r.stride + i < l.initialized := by
  simp only [stableView, decide_eq_true_eq] at h
  obtain ⟨b, m, g, s, valid, _, _, bound, size, _⟩ := h
  exact ⟨b, m, g, s, valid, bound, size, fun i hi => by omega⟩

/-- Refuse a torn secondary region. -/
theorem secondary_torn (a b x y : Nat) (h : x ≠ y) : stableSnapshot a b [(x, y)] = false := by
  by_cases hab : a = b
  · subst b
    by_cases hx : x = a
    · subst x
      simp [stableSnapshot, Ne.symm h]
    · simp [stableSnapshot, hx]
  · simp [stableSnapshot, hab]

/-- Both host orders survive the adapter. -/
theorem host_roundtrip (e : Endian) : fromIceOrder (toIceOrder e) = e := by cases e <;> rfl

/-- Both original header orders survive the adapter. -/
theorem ice_roundtrip (e : Transport.Iceoryx2.Endian) : toIceOrder (fromIceOrder e) = e := by
  cases e <;> rfl

/-- Projecting a narrower target never reuses a wider dependent maximum. -/
theorem ice_coherent (t : TargetParams) (g : Transport.Iceoryx2.Limits) :
    (iceLimits t g).coherent = true := by
  simp only [Transport.Iceoryx2.Limits.coherent, iceLimits, ↓reduceIte, decide_eq_true_eq]
  omega

/-- The additional canonical checks cannot hide a governed refusal. -/
theorem header_first (t : TargetParams) (g : Transport.Iceoryx2.Limits)
    (f : Transport.Iceoryx2.Frame) (err : Transport.Iceoryx2.Failure)
    (h : Transport.Iceoryx2.checkedCheck (iceLimits t g) f = some err) :
    canonicalFrame t g f = false := by simp [canonicalFrame, h]

/-- The entire capture, including every trailing padding byte, fits the projected limits. -/
theorem scan_bounded (t : TargetParams) (g : Transport.Iceoryx2.Limits)
    (f : Transport.Iceoryx2.Frame) (ok : canonicalFrame t g f = true) :
    f.region.length ≤ (iceLimits t g).objectMax ∧
    f.base + f.region.length ≤ (iceLimits t g).addressMax + 1 ∧
    ∀ i < f.region.length, f.base + i ≤ (iceLimits t g).addressMax := by
  simp only [canonicalFrame] at ok
  split at ok
  · contradiction
  · split at ok
    · contradiction
    · next h =>
      obtain ⟨_, _, _, _, _, size, last⟩ := Decidable.of_not_not h
      exact ⟨size, last, fun i hi => by omega⟩

/-- Positive addresses and the same interval separation as Iceoryx2.physical_disjoint.
The last header byte fits even when the header follows the region. -/
theorem header_placement (t : TargetParams) (g : Transport.Iceoryx2.Limits)
    (f : Transport.Iceoryx2.Frame) (ok : canonicalFrame t g f = true) :
    0 < f.base ∧ 0 < f.headerBase ∧
    f.headerBase + 40 ≤ (iceLimits t g).addressMax + 1 ∧
    (f.headerBase + 40 ≤ f.base ∨ f.base + f.region.length ≤ f.headerBase) := by
  simp only [canonicalFrame] at ok
  split at ok
  · contradiction
  · split at ok
    · contradiction
    · next h =>
      obtain ⟨base, _, header, last, separate, _⟩ := Decidable.of_not_not h
      exact ⟨base, header, last, separate⟩

end UPProtocol.Platform

namespace UPProtocol.Platform

/-- Even equality at startup says nothing about publication. -/
theorem unpublished_snapshot (after : Nat) (xs : List (Nat × Nat)) :
    stableSnapshot 0 after xs = false := by simp [stableSnapshot]

/-- A concurrent change rejects the entire image. -/
theorem primary_torn (a b : Nat) (xs : List (Nat × Nat)) (h : a ≠ b) :
    stableSnapshot a b xs = false := by simp [stableSnapshot, h]

/-- Every dependent region must be covered by the very same valid publication. -/
theorem published_snapshot (n : Nat) (xs : List (Nat × Nat)) (pos : n ≠ 0)
    (even : n % 2 = 0) (bound : n < 2 ^ 32 - 2) (agree : ∀ p ∈ xs, p = (n, n)) :
    stableSnapshot n n xs = true := by
  simp [stableSnapshot, pos, even, bound, List.all_eq_true]
  intro x y hp
  simpa using agree (x, y) hp

#guard !stableSnapshot 0 0 []
#guard !stableSnapshot 2 4 []
#guard !stableSnapshot 2 2 [(2, 4)]
#guard stableSnapshot 2 2 [(2, 2)]

end UPProtocol.Platform
