import UPProtocol.Spec.Wires.Identity
import UPProtocol.Thm.Wires.Profile

/-!
# Canonical Data-ID derivation and sender relations

## Main definitions
`deriveID` validates raw tuples. `configureRoute` checks relation and ID uniqueness.

## Main theorems
`membership_first` and `bound_id` separate raw admission from numeric declaration.

## up-spec References
* up-l1/wires/e2e-profile-v1/data-id-derivation.adoc (req~wire-e2e-data-id-profile-v1~2)
* up-l1/wires/e2e-profile-v1/sender-membership.adoc (req~wire-e2e-data-id-membership-exact~1,
  req~wire-e2e-data-id-setup-authority-context-checked~2)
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
  split at valid
  · contradiction
  split at valid
  · split at valid
    · contradiction
    · contradiction
    · exact collected_distinct _ _ _ _ _ (by simp) valid
  · exact collected_distinct _ _ _ _ _ (by simp) valid

/-- Applicable empty inputs require independent agreement at both ends. -/
theorem locality_bound (p : Plan) (r : Relation) (id : Nat)
    (applies : required p.key r.sender = true) (ok : checkRelation p r = .ok id) :
    ∃ name, context p.key.locality = some name ∧ context r.key.locality = some name ∧
      p.configured.context = some name ∧ r.configured.context = some name := by
  unfold checkRelation at ok
  simp only [applies,bind,Except.bind,throw,throwThe,MonadExceptOf.throw,pure,Except.pure] at ok
  repeat' first | contradiction | split at ok
  all_goals simp_all [authorityAgreement]
  all_goals grind

/-- When the agreement check succeeds, the comparison values are exactly equal:
`none` agrees only with explicit `none`, and a name only with the same canonical name. -/
theorem agreement_exact (c : Configured) (d : Locality) (b : Bool)
    (ok : authorityAgreement c d = .ok b) :
    d ≠ .missing ∧ ∃ x y, c.context = some x ∧ context d = some y ∧ (b = true ↔ x = y) := by
  unfold authorityAgreement at ok
  split at ok
  · cases ok
  · rename_i hd
    split at ok
    · cases ok
    · rename_i y hy
      split at ok
      · cases ok
      · rename_i x hx
        cases ok
        exact ⟨hd, x, y, hx, hy, by simp⟩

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

/-- An invalid route key (e.g., request at resource 0 with no fixed sink) is refused
even when `p.senders = []`, retaining every affected declared sender. -/
theorem empty_invalid_route_rejected (p : Plan) (hLoc : p.key.locality ≠ .missing)
    (hCtx : (context p.key.locality).isSome = true) (hBad : validRouteKey p.key = false) :
    validate p = .error ⟨p.key, "receiver", p.senders.head?.map Relation.sender,
      .invalidTuple, p.senders.map Relation.sender⟩ := by
  have hNone : (context p.key.locality).isNone = false := by
    cases h : context p.key.locality <;> simp [h] at hCtx ⊢
  simp [validate, hLoc, hNone, hBad]

/-- (`req~wire-e2e-data-id-setup-authority-context-checked~2`): when the applicable fixed sink
has an empty authority and the receiver's configured authority disagrees with its declared
locality, `validate` and `enable` reject before sender traversal—even when `p.senders = []`. -/
theorem empty_sink_authority_mismatch_rejected (p : Plan) (hLoc : p.key.locality ≠ .missing)
    (hCtx : (context p.key.locality).isSome = true) (hValid : validRouteKey p.key = true)
    (hSink : p.key.sink.any (fun dest => dest.authority.isEmpty) = true)
    (hMis : authorityAgreement p.configured p.key.locality = .ok false) :
    validate p = .error ⟨p.key, "receiver", p.senders.head?.map Relation.sender,
      .authorityMismatch, p.senders.map Relation.sender⟩ := by
  have hNone : (context p.key.locality).isNone = false := by
    cases h : context p.key.locality <;> simp [h] at hCtx ⊢
  simp [validate, hLoc, hNone, hValid, hSink, hMis]

/-- (`req~wire-e2e-data-id-setup-authority-context-checked~2`): an invalid configured receiver
authority is likewise rejected before sender traversal when the fixed sink is empty. -/
theorem empty_sink_invalid_configuration_rejected (p : Plan) (why : Problem)
    (hLoc : p.key.locality ≠ .missing) (hCtx : (context p.key.locality).isSome = true)
    (hValid : validRouteKey p.key = true)
    (hSink : p.key.sink.any (fun dest => dest.authority.isEmpty) = true)
    (hErr : authorityAgreement p.configured p.key.locality = .error why) :
    validate p = .error ⟨p.key, "receiver", p.senders.head?.map Relation.sender,
      why, p.senders.map Relation.sender⟩ := by
  have hNone : (context p.key.locality).isNone = false := by
    cases h : context p.key.locality <;> simp [h] at hCtx ⊢
  simp [validate, hLoc, hNone, hValid, hSink, hErr]

/-- A successful validation on an empty-authority fixed sink guarantees receiver configured
authority agrees with the declared locality even when `p.senders = []`. -/
theorem empty_sink_locality_bound (p : Plan) (ids : List Nat)
    (hSink : p.key.sink.any (fun dest => dest.authority.isEmpty) = true)
    (ok : validate p = .ok ids) :
    ∃ name, context p.key.locality = some name ∧ p.configured.context = some name := by
  unfold validate at ok
  dsimp only at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  split at ok
  · contradiction
  cases hAgr : authorityAgreement p.configured p.key.locality with
  | error why => rw [hAgr] at ok; contradiction
  | ok b =>
    cases b with
    | false => rw [hAgr] at ok; contradiction
    | true =>
      obtain ⟨_, x, y, hx, hy, hEq⟩ := agreement_exact p.configured p.key.locality true hAgr
      exact ⟨y, hy, hEq.mp rfl ▸ hx⟩

/-- A missing receiver locality refuses setup and retains every declared sender in order. -/
theorem missing_locality_names_all_senders (p : Plan) (hMiss : p.key.locality = .missing) :
    validate p = .error ⟨p.key, "receiver", p.senders.head?.map Relation.sender,
      .missingLocality, p.senders.map Relation.sender⟩ := by
  simp [validate, hMiss]

/-- An invalid receiver locality refuses setup and retains every declared sender in order. -/
theorem invalid_locality_names_all_senders (p : Plan) (hLoc : p.key.locality ≠ .missing)
    (hInv : (context p.key.locality).isNone = true) :
    validate p = .error ⟨p.key, "receiver", p.senders.head?.map Relation.sender,
      .invalidLocality, p.senders.map Relation.sender⟩ := by
  simp [validate, hLoc, hInv]

/-- A per-relation missing locality preserves the relation's role and exact single sender. -/
theorem relation_missing_locality_single_sender (p : Plan) (r : Relation)
    (hSame : {r.key with locality := p.key.locality} = p.key)
    (hMiss : r.key.locality = .missing) :
    checkRelation p r = .error ⟨p.key, r.role, some r.sender, .missingLocality, [r.sender]⟩ := by
  simp [checkRelation, hSame, hMiss, Bind.bind, Except.bind, throw, throwThe,
    MonadExceptOf.throw]

/-- Every accepted authority name fits within the 128-character canonical bound. -/
theorem authority_length_le (name out : String) (ok : authority name = some out) :
    name.length ≤ 128 := by
  unfold authority at ok
  simp only [Bind.bind, Option.bind, guard, failure, Alternative.failure] at ok
  split at ok
  · contradiction
  · rename_i heq
    split at heq
    · rename_i h; exact h.1
    · contradiction

/-- Two response `RouteKey` values with equal method and `sink = none` are still distinct when
their declared localities differ (`RouteKey` equality depends on all four fields). -/
theorem response_key_locality_distinct (m : Nat) (l1 l2 : Locality) (hDiff : l1 ≠ l2) :
    RouteKey.mk .response m none l1 ≠ RouteKey.mk .response m none l2 := by
  intro h
  cases h
  exact hDiff rfl

/-- Zero-sender Request with an empty-authority fixed sink and mismatched receiver authority is
rejected by `enable`, naming route and `"receiver"` with `sender = none`. -/
theorem empty_sink_request_zero_senders_mismatch (m : Nat) (dest : RawSource) (loc : Locality)
    (cfg : Configured) (hEmpty : dest.authority.isEmpty = true) (hLoc : loc ≠ .missing)
    (hCtx : (context loc).isSome = true)
    (hValid : validRouteKey ⟨.request, m, some dest, loc⟩ = true)
    (hMis : authorityAgreement cfg loc = .ok false) :
    let k : RouteKey := ⟨.request, m, some dest, loc⟩
    (enable ⟨k, [], cfg⟩).map Enabled.ids =
      .error ⟨k, "receiver", none, .authorityMismatch, []⟩ := by
  intro k
  have hVal : validate ⟨k, [], cfg⟩ = .error ⟨k, "receiver", none, .authorityMismatch, []⟩ := by
    simpa [k] using empty_sink_authority_mismatch_rejected ⟨k, [], cfg⟩ hLoc hCtx hValid
      (by simp [k, hEmpty]) hMis
  unfold enable
  split
  · rename_i why hEq
    rw [hVal] at hEq
    cases hEq
    rfl
  · rename_i ids hEq
    rw [hVal] at hEq
    contradiction

/-- Zero-sender Notification with an empty-authority fixed sink and mismatched receiver authority
is rejected by `enable`, naming route and `"receiver"` with `sender = none`. -/
theorem empty_sink_notification_zero_senders_mismatch (t : Nat) (dest : RawSource)
    (loc : Locality) (cfg : Configured) (hEmpty : dest.authority.isEmpty = true)
    (hLoc : loc ≠ .missing) (hCtx : (context loc).isSome = true)
    (hValid : validRouteKey ⟨.notification, t, some dest, loc⟩ = true)
    (hMis : authorityAgreement cfg loc = .ok false) :
    let k : RouteKey := ⟨.notification, t, some dest, loc⟩
    (enable ⟨k, [], cfg⟩).map Enabled.ids =
      .error ⟨k, "receiver", none, .authorityMismatch, []⟩ := by
  intro k
  have hVal : validate ⟨k, [], cfg⟩ = .error ⟨k, "receiver", none, .authorityMismatch, []⟩ := by
    simpa [k] using empty_sink_authority_mismatch_rejected ⟨k, [], cfg⟩ hLoc hCtx hValid
      (by simp [k, hEmpty]) hMis
  unfold enable
  split
  · rename_i why hEq
    rw [hVal] at hEq
    cases hEq
    rfl
  · rename_i ids hEq
    rw [hVal] at hEq
    contradiction

/-! ## Regression controls for receiver setup, shared faults, and configuration mapping -/

private def emptyReqKey : RouteKey :=
  ⟨.request, 1, some ⟨"", 1, 1, 1, 1⟩, .explicitNone⟩

private def emptyNotifKey : RouteKey :=
  ⟨.notification, 0x8001, some ⟨"", 1, 1, 1, 0⟩, .explicitNone⟩

private def explicitReqKey : RouteKey :=
  ⟨.request, 1, some ⟨"svc.example", 1, 1, 1, 1⟩, .explicitNone⟩

private def enableError (p : Plan) : Option Issue :=
  match enable p with
  | .error e => some e
  | .ok _ => none

private def validateError (p : Plan) : Option Issue :=
  match validate p with
  | .error e => some e
  | .ok _ => none

private def agreeResult (c : Configured) (d : Locality) : Sum Problem Bool :=
  match authorityAgreement c d with
  | .error e => .inl e
  | .ok b => .inr b

-- CA-08:B01 Request zero-sender regressions and matching control.
#guard enableError ⟨emptyReqKey, [], .name "node"⟩ ==
  some ⟨emptyReqKey, "receiver", none, .authorityMismatch, []⟩
#guard enableError ⟨{emptyReqKey with locality := .named "node"}, [], .unconfigured⟩ ==
  some ⟨{emptyReqKey with locality := .named "node"}, "receiver", none, .authorityMismatch, []⟩
#guard enableError ⟨emptyReqKey, [], .name "Bad Name"⟩ ==
  some ⟨emptyReqKey, "receiver", none, .invalidConfiguration, []⟩
#guard (enable ⟨emptyReqKey, [], .unconfigured⟩).toOption.map Enabled.ids == some []

-- CA-08:B01 Notification zero-sender regressions and matching control.
#guard enableError ⟨emptyNotifKey, [], .name "node"⟩ ==
  some ⟨emptyNotifKey, "receiver", none, .authorityMismatch, []⟩
#guard enableError ⟨{emptyNotifKey with locality := .named "node"}, [], .unconfigured⟩ ==
  some ⟨{emptyNotifKey with locality := .named "node"}, "receiver", none, .authorityMismatch, []⟩
#guard enableError ⟨emptyNotifKey, [], .name ""⟩ ==
  some ⟨emptyNotifKey, "receiver", none, .invalidConfiguration, []⟩
#guard (enable ⟨{emptyNotifKey with locality := .named "node"}, [],
  .name "node"⟩).toOption.map Enabled.ids == some []

-- Explicit-only fixed sink with zero senders leaves local authority agreement inactive.
#guard (enable ⟨explicitReqKey, [], .name "node"⟩).toOption.map Enabled.ids == some []

private def pubKey : RouteKey := ⟨.publish, 0x8001, none, .explicitNone⟩
private def srcA : RawSource := ⟨"", 1, 1, 1, 0x8001⟩
private def srcB : RawSource := ⟨"", 2, 1, 1, 0x8001⟩
private def srcExp : RawSource := ⟨"pub.example", 3, 1, 1, 0x8001⟩
private def relA : Relation := ⟨"sender-a", srcA, pubKey, .unconfigured⟩
private def relB : Relation := ⟨"receiver", srcB, pubKey, .unconfigured⟩
private def relExp : Relation := ⟨"explicit", srcExp, pubKey, .unconfigured⟩

-- Shared receiver faults retain all affected declared senders in both relation orders;
-- empty-source receiver authority faults retain all and only empty-authority senders;
-- single-relation faults retain only the offending sender.
#guard validateError ⟨{pubKey with locality := .missing}, [relA, relB], .unconfigured⟩ ==
  some ⟨{pubKey with locality := .missing}, "receiver", some srcA,
    .missingLocality, [srcA, srcB]⟩
#guard validateError ⟨{pubKey with locality := .missing}, [relB, relA], .unconfigured⟩ ==
  some ⟨{pubKey with locality := .missing}, "receiver", some srcB,
    .missingLocality, [srcB, srcA]⟩
#guard validateError ⟨{pubKey with locality := .named ""}, [relB, relA], .unconfigured⟩ ==
  some ⟨{pubKey with locality := .named ""}, "receiver", some srcB,
    .invalidLocality, [srcB, srcA]⟩
#guard validateError ⟨pubKey, [relExp, relA, relB], .name "node"⟩ ==
  some ⟨pubKey, "receiver", some srcA, .authorityMismatch, [srcA, srcB]⟩
#guard validateError ⟨pubKey, [relA, {relB with key := {pubKey with locality := .missing}}],
  .unconfigured⟩ ==
  some ⟨pubKey, "receiver", some srcB, .missingLocality, [srcB]⟩

-- Legacy Configured.ofLocality + authorityAgreement across absent, invalid and named configs.
#guard agreeResult (Configured.ofLocality .missing) .explicitNone == .inr true
#guard agreeResult (Configured.ofLocality .explicitNone) .explicitNone == .inr true
#guard agreeResult (Configured.ofLocality (.named "")) .explicitNone == .inl .invalidConfiguration
#guard agreeResult (Configured.ofLocality (.named "Bad Name")) (.named "local.example") ==
  .inl .invalidConfiguration
#guard agreeResult (Configured.ofLocality (.named "local.example")) (.named "local.example") ==
  .inr true
#guard agreeResult (Configured.ofLocality (.named "local.example")) .explicitNone == .inr false

end UPProtocol.Wires.E2E
