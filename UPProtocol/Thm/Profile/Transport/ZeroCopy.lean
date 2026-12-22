import UPProtocol.Spec.Profile.Transport.ZeroCopy

/-!
# Profile Transport Zero-Copy release observation proofs

Universal projection and counting laws for `observeRelease` at the completion boundary.

## Main theorems

* `observeRelease_deferred`, `observeRelease_immediate`, `observeRelease_element`,
  `observeRelease_binding_eq_some_iff`, `observeRelease_record_counts`.

## up-spec References

* `safety/requirements/up-rust/up-l1/runtime/transitive-cleanup-and-capacity.adoc`
  * `req~ssr-release-completion-counted~1`
  * `req~ssr-release-completion-counted-binding~1`
-/

namespace UPProtocol.Profile.Transport.ZeroCopy

/-- A deferred release emits both the element observation and `some id` for the binding. -/
theorem observeRelease_deferred {ι : Type} (id : ι) :
    observeRelease id true = ⟨id, some id⟩ := rfl

/-- A non-deferred (immediate) release emits the element observation and `none` for the binding. -/
theorem observeRelease_immediate {ι : Type} (id : ι) :
    observeRelease id false = ⟨id, none⟩ := rfl

/-- The element projection always carries the released identity regardless of deferral. -/
theorem observeRelease_element {ι : Type} (id : ι) (deferred : Bool) :
    (observeRelease id deferred).element = id := rfl

/-- Exact characterization of when `observeRelease` produces a binding observation. -/
theorem observeRelease_binding_eq_some_iff {ι : Type} (id x : ι) (deferred : Bool) :
    (observeRelease id deferred).binding = some x ↔ deferred = true ∧ x = id := by
  cases deferred <;> simp [observeRelease, eq_comm]

/-- Recording `observeRelease id deferred` always increments `element` by `1` and increments
`binding` by `1` if and only if `deferred = true`. -/
theorem observeRelease_record_counts {ι : Type} (c : ReleaseCounts) (id : ι) (deferred : Bool) :
    c.record (observeRelease id deferred) =
      ⟨c.element + 1, if deferred then c.binding + 1 else c.binding⟩ := by
  cases deferred <;> rfl

end UPProtocol.Profile.Transport.ZeroCopy
