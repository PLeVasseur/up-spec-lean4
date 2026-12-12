import UPProtocol.Spec.Wires.Identity
import UPProtocol.Thm.Wires.Profile

/-!
# Canonical Data-ID derivation and sender relations

## Main definitions
`deriveID` validates raw tuples. `configureRoute` checks relation and ID uniqueness.

## Main theorems
`membership_first` and `bound_id` separate raw admission from numeric declaration.

## up-spec References
* up-l1/wires/e2e-profile-v1/data-id-derivation.adoc (req~wire-e2e-data-id-profile-v1~1)
* up-l1/wires/e2e-profile-v1/sender-membership.adoc (req~wire-e2e-data-id-membership-exact~1)
-/

namespace UPProtocol.Wires.E2E

/-- Missing raw membership suppresses both substitution and expected-ID derivation. -/
theorem membership_first (p : Plan) (s : RawSource) (empty : required p.key s = true)
    (missing : s ∉ p.senders.map Relation.sender) : bindSource p s = .undeclaredSource := by
  simp [bindSource, member, empty, missing]

/-- Every enabled table has unique IDs. Colliding SHA-256 prefixes prevent setup. -/
theorem ids_distinct (p : Plan) (ids : List Nat) (ok : configureRoute p = some ids) :
    ids.Nodup := by
  unfold configureRoute at ok
  cases localOk : (context p.key.locality).isSome
  · simp [localOk,guard] at ok; contradiction
  rw [localOk] at ok
  by_cases h : (p.senders.map Relation.sender).Nodup
  · cases a : p.senders.mapM (provision p.key) with
    | none => simp [h, a, guard] at ok
    | some ns =>
      by_cases nd : ns.Nodup
      · simp [h, a, nd, guard] at ok
        exact ok ▸ nd
      · simp [h, a, nd, guard] at ok
        contradiction
  · simp [h, guard] at ok
    contradiction

/-- Admission ties the actual raw metadata to the method, tuple digest and enabled table. -/
theorem bound_id (p : Plan) (s : RawSource) (n : Numbers) (id : Nat)
    (bound : bindSource p s = .bound n) (ok : classifyID n id = none) :
    member p s = true ∧ deriveID p.key s = some id ∧ configureRoute p = some n.declared ∧
    id ∈ n.declared ∧ n.declared.Nodup := by
  unfold bindSource at bound
  split at bound
  · contradiction
  rename_i check
  split at bound
  · contradiction
  · contradiction
  rename_i ids expected config computed
  cases bound
  obtain ⟨mem, same⟩ := (numerical_sound _ _).mp ok
  exact ⟨by simpa using check, same.symm ▸ computed, config, mem, ids_distinct p ids config⟩

end UPProtocol.Wires.E2E
