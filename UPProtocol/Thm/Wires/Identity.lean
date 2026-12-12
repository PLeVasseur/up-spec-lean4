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

private theorem collected_distinct (p : Plan) (rs : List Relation)
    (seen : List RawSource) (ids ns : List Nat) (old : ids.Nodup)
    (ok : collectIDs p seen ids rs = .ok ns) : ns.Nodup := by
  induction rs generalizing ids seen with
  | nil =>
    simp [collectIDs] at ok
    subst ns
    exact List.pairwise_reverse.mpr (old.imp (fun h => Ne.symm h))
  | cons r rs ih =>
    simp only [collectIDs, bind, Except.bind] at ok
    split at ok
    · contradiction
    split at ok
    · contradiction
    split at ok
    · contradiction
    exact ih _ _ (List.nodup_cons.mpr ⟨‹_›,old⟩) ok

/-- Every enabled table has unique IDs. Colliding SHA-256 prefixes prevent setup. -/
theorem ids_distinct (p : Plan) (ids : List Nat) (ok : configureRoute p = some ids) :
    ids.Nodup := by
  unfold configureRoute enable at ok
  split at ok
  · contradiction
  rename_i ns valid
  cases ok
  unfold validate at valid
  split at valid
  · contradiction
  split at valid
  · contradiction
  exact collected_distinct _ _ _ _ _ (by simp) valid

/-- Applicable empty inputs require independent agreement at both ends. -/
theorem locality_bound (p : Plan) (r : Relation) (id : Nat)
    (applies : required p.key r.sender = true) (ok : checkRelation p r = .ok id) :
    ∃ name, context p.key.locality = some name ∧ context r.key.locality = some name ∧
      context p.configured = some name ∧ context r.configured = some name := by
  unfold checkRelation at ok
  simp only [applies,bind,Except.bind,throw,throwThe,MonadExceptOf.throw,pure,Except.pure] at ok
  grind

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
