import UPProtocol.Spec.Safety.Publication
import UPProtocol.Thm.Platform.Memory

/-! # No stamp reuse within an epoch and no partial publication -/
namespace UPProtocol.Platform

/-- Successful acquisition marks the image odd before advancing the publication pair. -/
theorem publish_progress (x : Bool) (s busy next : Stamp)
    (h : (beginPublish x s).2 = some (busy, next)) :
    x = true ∧ busy.version % 2 = 1 ∧ next.epoch < 2^32 ∧
      (s.epoch < next.epoch ∨ (s.epoch = next.epoch ∧ s.version < next.version)) ∧
      next.version ≤ 0xfffffffc ∧ next.version ≠ 0 ∧ next.version % 2 = 0 := by
  unfold beginPublish at h
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · contradiction
  cases h
  simp_all
  split <;> simp_all <;> omega

/-- An interrupted write cannot be treated as another available writer slot. -/
theorem stopped_writer (s : Stamp) (h : s.version % 2 = 1) :
    beginPublish true s = (.aborted, none) := by simp [beginPublish, h]

/-- Successful capture preserves both endpoints and the exact ordered data prefix. -/
theorem captured_bytes (a b : Stamp) (parts : List Segment) (n bound cap : Nat)
    (ok : Bool) (h : (capture a b parts n bound cap ok).1 = .ok) :
    a = b ∧ a.version ≠ 0 ∧ n ≤ bound ∧ n ≤ cap ∧ ok = true ∧
    (capture a b parts n bound cap ok).2 =
      parts.flatMap (·.bytes) ++ List.replicate (cap - n) 0 := by
  simp only [capture] at *
  split at h
  · contradiction
  · next first =>
    rw [ite_eq_right first]
    split at h
    · contradiction
    · next second =>
      rw [ite_eq_right second]
      split at h
      · contradiction
      · next short =>
        rw [ite_eq_right short]
        cases a
        cases b
        simp [stableSnapshot] at first
        simp at second
        simp_all
        omega

#guard (beginPublish false ⟨0, 2⟩).1 == .failedPrecondition
#guard (beginPublish true ⟨0, 0xffffffff⟩).1 == .aborted
#guard (beginPublish true ⟨0xffffffff, 0xfffffffc⟩).1 == .resourceExhausted
#guard (beginPublish true ⟨1, 0xfffffffe⟩).1 == .invalidArgument
#guard (beginPublish true ⟨1, 0xfffffffc⟩).2 == some (⟨1, 0xfffffffd⟩, ⟨2, 2⟩)
#guard capture ⟨1, 2⟩ ⟨2, 2⟩ [] 99 0 0 true == (.aborted, [])
#guard capture ⟨1, 2⟩ ⟨1, 2⟩ [] 99 0 0 true == (.dataLoss, [])
#guard capture ⟨1, 2⟩ ⟨1, 2⟩ [⟨⟨1, 2⟩, ⟨1, 2⟩, [1]⟩] 1 1 0 true == (.outOfRange, [])
#guard let a : Stamp := ⟨1, 2⟩
       capture a a [⟨a, a, [1]⟩, ⟨a, a, [2]⟩] 2 2 3 true == (.ok, [1, 2, 0])

end UPProtocol.Platform
