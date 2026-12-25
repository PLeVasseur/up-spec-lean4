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

-- Request zero-sender regressions and matching control.
#guard enableError ⟨emptyReqKey, [], .name "node"⟩ ==
  some ⟨emptyReqKey, "receiver", none, .authorityMismatch, []⟩
#guard enableError ⟨{emptyReqKey with locality := .named "node"}, [], .unconfigured⟩ ==
  some ⟨{emptyReqKey with locality := .named "node"}, "receiver", none, .authorityMismatch, []⟩
#guard enableError ⟨emptyReqKey, [], .name "Bad Name"⟩ ==
  some ⟨emptyReqKey, "receiver", none, .invalidConfiguration, []⟩
#guard (enable ⟨emptyReqKey, [], .unconfigured⟩).toOption.map Enabled.ids == some []

-- Notification zero-sender regressions and matching control.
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

/-! ## Resource domains, canonical tuples and authority agreement -/

/-- A publish route is in domain exactly when source and route are both topic numbers. -/
theorem resourceDomain_publish (src route : Nat) :
    resourceDomain .publish src route none = true ↔
      (0x8000 ≤ src ∧ src < 0xffff) ∧ (0x8000 ≤ route ∧ route < 0xffff) := by
  simp [resourceDomain]

/-- A response route is in domain exactly when source and route are both method numbers. -/
theorem resourceDomain_response (src route : Nat) :
    resourceDomain .response src route none = true ↔
      (1 ≤ src ∧ src ≤ 0x7fff) ∧ (1 ≤ route ∧ route ≤ 0x7fff) := by
  simp [resourceDomain]

/-- A notification additionally requires a fixed sink with resource zero. -/
theorem resourceDomain_notification (src route : Nat) (dest : Canonical) :
    resourceDomain .notification src route (some dest) = true ↔
      (0x8000 ≤ src ∧ src < 0xffff) ∧ (0x8000 ≤ route ∧ route < 0xffff) ∧
        dest.resource = 0 := by
  simp [resourceDomain, and_assoc]

/-- A request requires a zero source resource and method numbers on route and fixed sink. -/
theorem resourceDomain_request (src route : Nat) (dest : Canonical) :
    resourceDomain .request src route (some dest) = true ↔
      src = 0 ∧ (1 ≤ route ∧ route ≤ 0x7fff) ∧
        (1 ≤ dest.resource ∧ dest.resource ≤ 0x7fff) := by
  simp [resourceDomain, and_assoc]

/-- The unspecified kind is outside every resource domain. -/
theorem resourceDomain_unspecified (src route : Nat) (sink : Option Canonical) :
    resourceDomain .unspecified src route sink = false := by
  cases sink <;> simp [resourceDomain]

/-- A fixed sink is not applicable to publish or response routes. -/
theorem resourceDomain_inapplicable_sink (kind : UMessageType) (src route : Nat)
    (dest : Canonical) (h : kind = .publish ∨ kind = .response) :
    resourceDomain kind src route (some dest) = false := by
  rcases h with rfl | rfl <;> simp [resourceDomain]

/-- A notification or request without its fixed sink is out of domain. -/
theorem resourceDomain_missing_sink (kind : UMessageType) (src route : Nat)
    (h : kind = .notification ∨ kind = .request) :
    resourceDomain kind src route none = false := by
  rcases h with rfl | rfl <;> simp [resourceDomain]

/-- Topic lower boundary: a publish source below `0x8000` is refused. -/
theorem resourceDomain_publish_below (src route : Nat) (h : src < 0x8000) :
    resourceDomain .publish src route none = false := by
  simp only [resourceDomain, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  omega

/-- Topic upper boundary: the wildcard `0xffff` and anything above it is refused. -/
theorem resourceDomain_publish_wildcard (src route : Nat) (h : 0xffff ≤ src) :
    resourceDomain .publish src route none = false := by
  simp only [resourceDomain, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  omega

/-- Method boundaries: a response source of zero or above `0x7fff` is refused. -/
theorem resourceDomain_response_outside (src route : Nat) (h : src = 0 ∨ 0x7fff < src) :
    resourceDomain .response src route none = false := by
  simp only [resourceDomain, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  omega

/-- A request whose source resource is nonzero is refused, whatever the route. -/
theorem resourceDomain_request_source (src route : Nat) (dest : Canonical) (h : src ≠ 0) :
    resourceDomain .request src route (some dest) = false := by
  simp [resourceDomain, h]

/-- A notification whose fixed sink names a nonzero resource is refused. -/
theorem resourceDomain_notification_sink (src route : Nat) (dest : Canonical)
    (h : dest.resource ≠ 0) : resourceDomain .notification src route (some dest) = false := by
  simp [resourceDomain, h]

/-- An out-of-domain resource combination derives no tuple. -/
theorem canonicalTuple_out_of_domain (kind : UMessageType) (src : Canonical) (route : Nat)
    (sink : Option Canonical) (h : resourceDomain kind src.resource route sink = false) :
    canonicalTuple kind src route sink = none := by
  simp [canonicalTuple, h, guard, failure, Alternative.failure]

/-- The unspecified kind derives no tuple. -/
theorem canonicalTuple_unspecified (src : Canonical) (route : Nat) (sink : Option Canonical) :
    canonicalTuple .unspecified src route sink = none :=
  canonicalTuple_out_of_domain _ _ _ _ (resourceDomain_unspecified _ _ _)

/-- A sender that fails canonical serialization derives no tuple. -/
theorem canonicalTuple_bad_sender (kind : UMessageType) (src : Canonical) (route : Nat)
    (sink : Option Canonical) (h : uriBytes src = none) :
    canonicalTuple kind src route sink = none := by
  cases hd : resourceDomain kind src.resource route sink <;>
    simp [canonicalTuple, h, hd, guard, failure, Alternative.failure]

/-- A fixed sink that fails canonical serialization derives no tuple. -/
theorem canonicalTuple_bad_sink (kind : UMessageType) (src dest : Canonical) (route : Nat)
    (h : uriBytes dest = none) : canonicalTuple kind src route (some dest) = none := by
  cases hd : resourceDomain kind src.resource route (some dest) <;>
    cases hs : uriBytes src <;>
    simp [canonicalTuple, h, hd, hs, guard, failure, Alternative.failure]

/-- Exact publish tuple: tag `1`, the sender bytes, the route and the no-sink marker `0`. -/
theorem canonicalTuple_publish (src : Canonical) (route : Nat) (sender : Bytes)
    (dom : resourceDomain .publish src.resource route none = true)
    (hs : uriBytes src = some sender) :
    canonicalTuple .publish src route none =
      some (derivationTag ++ [1] ++ sender ++ writeBE 2 route ++ [0]) := by
  simp [canonicalTuple, dom, hs, guard]

/-- Exact response tuple: tag `3`, the sender bytes, the route and the no-sink marker `0`. -/
theorem canonicalTuple_response (src : Canonical) (route : Nat) (sender : Bytes)
    (dom : resourceDomain .response src.resource route none = true)
    (hs : uriBytes src = some sender) :
    canonicalTuple .response src route none =
      some (derivationTag ++ [3] ++ sender ++ writeBE 2 route ++ [0]) := by
  simp [canonicalTuple, dom, hs, guard]

/-- Exact request tuple: tag `2` and the fixed sink bytes behind the sink marker `1`. -/
theorem canonicalTuple_request (src dest : Canonical) (route : Nat) (sender tail : Bytes)
    (dom : resourceDomain .request src.resource route (some dest) = true)
    (hs : uriBytes src = some sender) (hd : uriBytes dest = some tail) :
    canonicalTuple .request src route (some dest) =
      some (derivationTag ++ [2] ++ sender ++ writeBE 2 route ++ 1 :: tail) := by
  simp [canonicalTuple, dom, hs, hd, guard]

/-- Exact notification tuple: tag `4` and the fixed sink bytes behind the sink marker `1`. -/
theorem canonicalTuple_notification (src dest : Canonical) (route : Nat) (sender tail : Bytes)
    (dom : resourceDomain .notification src.resource route (some dest) = true)
    (hs : uriBytes src = some sender) (hd : uriBytes dest = some tail) :
    canonicalTuple .notification src route (some dest) =
      some (derivationTag ++ [4] ++ sender ++ writeBE 2 route ++ 1 :: tail) := by
  simp [canonicalTuple, dom, hs, hd, guard]

/-- A tuple is derived exactly when the resources are in domain and the sender and any fixed
sink serialize. -/
theorem canonicalTuple_isSome_iff (kind : UMessageType) (src : Canonical) (route : Nat)
    (sink : Option Canonical) :
    (canonicalTuple kind src route sink).isSome = true ↔
      resourceDomain kind src.resource route sink = true ∧ (uriBytes src).isSome = true ∧
        ∀ dest, sink = some dest → (uriBytes dest).isSome = true := by
  cases hd : resourceDomain kind src.resource route sink
  · simp [canonicalTuple_out_of_domain kind src route sink hd]
  cases hs : uriBytes src
  · simp [canonicalTuple_bad_sender kind src route sink hs]
  cases sink with
  | none => simp [canonicalTuple, hd, hs, guard]
  | some dest =>
    cases ht : uriBytes dest
    · simp [canonicalTuple_bad_sink kind src dest route ht, ht]
    · simp [canonicalTuple, hd, hs, ht, guard]

/-- Every derived tuple starts with the versioned domain separator. -/
theorem canonicalTuple_tagged (kind : UMessageType) (src : Canonical) (route : Nat)
    (sink : Option Canonical) (bs : Bytes) (h : canonicalTuple kind src route sink = some bs) :
    derivationTag <+: bs := by
  cases hd : resourceDomain kind src.resource route sink
  · rw [canonicalTuple_out_of_domain kind src route sink hd] at h
    cases h
  cases hs : uriBytes src
  · rw [canonicalTuple_bad_sender kind src route sink hs] at h
    cases h
  cases sink with
  | none =>
    simp [canonicalTuple, hd, hs, guard] at h
    exact ⟨_, h⟩
  | some dest =>
    cases ht : uriBytes dest
    · rw [canonicalTuple_bad_sink kind src dest route ht] at h
      cases h
    · simp [canonicalTuple, hd, hs, ht, guard] at h
      exact ⟨_, h⟩

/-- A legacy locality reads as unconfigured exactly when it is absent or explicit none. -/
theorem ofLocality_unconfigured_iff (d : Locality) :
    Configured.ofLocality d = .unconfigured ↔ d = .missing ∨ d = .explicitNone := by
  cases d <;> simp [Configured.ofLocality]

/-- A legacy locality reads as a configured name exactly when it declares that name. -/
theorem ofLocality_name_iff (d : Locality) (s : String) :
    Configured.ofLocality d = .name s ↔ d = .named s := by
  cases d <;> simp [Configured.ofLocality]

/-- A legacy named locality keeps its comparison value, so an invalid name stays invalid. -/
theorem ofLocality_named_context (s : String) :
    (Configured.ofLocality (.named s)).context = context (.named s) := rfl

/-- Legacy absence and explicit none both compare as the distinguished empty context. -/
theorem ofLocality_absent_context (d : Locality) (h : d = .missing ∨ d = .explicitNone) :
    (Configured.ofLocality d).context = some "" := by
  rcases h with rfl | rfl <;> rfl

/-- A valid declaration read back as its own configuration agrees with itself. -/
theorem ofLocality_self_agreement (d : Locality) (declared : String) (present : d ≠ .missing)
    (valid : context d = some declared) :
    authorityAgreement (Configured.ofLocality d) d = .ok true := by
  cases d with
  | missing => exact absurd rfl present
  | explicitNone =>
    simp [authorityAgreement, Configured.ofLocality, Configured.context, context]
  | named s =>
    have same : (Configured.ofLocality (.named s)).context = some declared := valid
    simp [authorityAgreement, same, valid]

/-- An absent declaration is refused first, whatever the configuration. -/
theorem authorityAgreement_missing (c : Configured) :
    authorityAgreement c .missing = .error .missingLocality := by
  simp [authorityAgreement]

/-- A present but invalid declaration is refused as `invalidLocality` before the configuration
is read. -/
theorem authorityAgreement_invalidLocality (c : Configured) (d : Locality)
    (present : d ≠ .missing) (bad : context d = none) :
    authorityAgreement c d = .error .invalidLocality := by
  simp [authorityAgreement, present, bad]

/-- A valid declaration against an invalid configured name is refused as
`invalidConfiguration`, never read as intentional absence. -/
theorem authorityAgreement_invalidConfiguration (c : Configured) (d : Locality)
    (declared : String) (present : d ≠ .missing) (valid : context d = some declared)
    (bad : c.context = none) : authorityAgreement c d = .error .invalidConfiguration := by
  simp [authorityAgreement, present, valid, bad]

/-- With both values valid the verdict is their exact equality. -/
theorem authorityAgreement_compared (c : Configured) (d : Locality) (declared configured : String)
    (present : d ≠ .missing) (valid : context d = some declared)
    (config : c.context = some configured) :
    authorityAgreement c d = .ok (configured == declared) := by
  simp [authorityAgreement, present, valid, config]

/-- `missingLocality` is reported for exactly an absent declaration. -/
theorem authorityAgreement_missing_iff (c : Configured) (d : Locality) :
    authorityAgreement c d = .error .missingLocality ↔ d = .missing := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro present
    cases hd : context d with
    | none => rw [authorityAgreement_invalidLocality c d present hd] at h; cases h
    | some declared =>
      cases hc : c.context with
      | none =>
        rw [authorityAgreement_invalidConfiguration c d declared present hd hc] at h
        cases h
      | some configured =>
        rw [authorityAgreement_compared c d declared configured present hd hc] at h
        cases h
  · rintro rfl
    exact authorityAgreement_missing c

/-- The refusal vocabulary is closed: agreement never reports a mismatch, conflict or collision
as an error. -/
theorem authorityAgreement_error_closed (c : Configured) (d : Locality) (why : Problem)
    (h : authorityAgreement c d = .error why) :
    why = .missingLocality ∨ why = .invalidLocality ∨ why = .invalidConfiguration := by
  unfold authorityAgreement at h
  repeat' split at h
  all_goals cases h
  all_goals simp

/-- Agreement holds exactly for a present declaration whose canonical context equals the
configured one. -/
theorem authorityAgreement_true_iff (c : Configured) (d : Locality) :
    authorityAgreement c d = .ok true ↔
      d ≠ .missing ∧ ∃ a, context d = some a ∧ c.context = some a := by
  by_cases present : d = .missing
  · subst present
    simp [authorityAgreement]
  cases hd : context d with
  | none => simp [authorityAgreement, present, hd]
  | some declared =>
    cases hc : c.context with
    | none => simp [authorityAgreement, present, hd, hc]
    | some configured =>
      rw [authorityAgreement_compared c d declared configured present hd hc]
      constructor
      · intro h
        have same : configured = declared := by simpa using h
        exact ⟨present, declared, rfl, by rw [same]⟩
      · rintro ⟨_, a, ha, hb⟩
        cases ha
        cases hb
        simp

/-- An empty declared name is an invalid locality, distinct from explicit none. -/
theorem authorityAgreement_empty_name (c : Configured) :
    authorityAgreement c (.named "") = .error .invalidLocality :=
  authorityAgreement_invalidLocality c _ (fun h => nomatch h) rfl

/-- An empty configured name is an invalid configuration, never an unconfigured role. -/
theorem authorityAgreement_empty_configuration (d : Locality) (declared : String)
    (present : d ≠ .missing) (valid : context d = some declared) :
    authorityAgreement (.name "") d = .error .invalidConfiguration :=
  authorityAgreement_invalidConfiguration _ d declared present valid rfl

/-! The Spec keeps `normalize`, `literal`, `groups` and `dotted` file-private, so no theorem
outside that file can name them. The following statements pin the field-range, authority and
substitution behavior of `normalize` through its public caller `tuple`. -/

private theorem normalized_fields (ctx : String) (s : RawSource) (c : Canonical)
    (h : (do
      let name ← authority s.authority
      guard (0 ≤ s.typeId ∧ 1 ≤ s.instanceId ∧ 0 ≤ s.major ∧ 0 ≤ s.resource)
      return ⟨if name.isEmpty then ctx else name, s.typeId.toNat, s.instanceId.toNat,
        s.major.toNat, s.resource.toNat⟩ : Option Canonical) = some c) :
    (0 ≤ s.typeId ∧ 1 ≤ s.instanceId ∧ 0 ≤ s.major ∧ 0 ≤ s.resource) ∧
      ∃ name, authority s.authority = some name ∧
        c = ⟨if name.isEmpty then ctx else name, s.typeId.toNat, s.instanceId.toNat,
          s.major.toNat, s.resource.toNat⟩ := by
  cases ha : authority s.authority with
  | none => simp [ha] at h
  | some name =>
    by_cases ok : 0 ≤ s.typeId ∧ 1 ≤ s.instanceId ∧ 0 ≤ s.major ∧ 0 ≤ s.resource
    · simp [ha, ok, guard] at h
      exact ⟨ok, name, rfl, by simpa using h.symm⟩
    · simp [ha, ok, guard, failure, Alternative.failure] at h

/-- A derived tuple implies every signed sender field was in range: non-negative type, major
and resource, and an instance of at least one. -/
theorem tuple_fields_in_range (k : RouteKey) (s : RawSource) (bs : Bytes)
    (h : tuple k s = some bs) :
    0 ≤ s.typeId ∧ 1 ≤ s.instanceId ∧ 0 ≤ s.major ∧ 0 ≤ s.resource := by
  unfold tuple at h
  cases hc : context k.locality with
  | none => simp [hc] at h
  | some ctx =>
    simp only [hc, Option.bind_eq_bind, Option.bind_some] at h
    obtain ⟨c, hn, -⟩ := Option.bind_eq_some_iff.mp h
    exact (normalized_fields ctx s c hn).1

/-- Instance boundary: a sender instance of zero, or any negative signed field, derives no
tuple. -/
theorem tuple_field_out_of_range (k : RouteKey) (s : RawSource)
    (bad : s.typeId < 0 ∨ s.instanceId < 1 ∨ s.major < 0 ∨ s.resource < 0) :
    tuple k s = none := by
  cases h : tuple k s with
  | none => rfl
  | some bs =>
    have := tuple_fields_in_range k s bs h
    omega

/-- A sender authority that fails canonicalization derives no tuple. -/
theorem tuple_bad_authority (k : RouteKey) (s : RawSource) (bad : authority s.authority = none) :
    tuple k s = none := by
  cases h : tuple k s with
  | none => rfl
  | some bs =>
    unfold tuple at h
    cases hc : context k.locality with
    | none => simp [hc] at h
    | some ctx =>
      simp only [hc, Option.bind_eq_bind, Option.bind_some] at h
      obtain ⟨c, hn, -⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨-, name, ha, -⟩ := normalized_fields ctx s c hn
      rw [bad] at ha
      cases ha

/-- A missing or invalid locality declaration derives no tuple. -/
theorem tuple_bad_locality (k : RouteKey) (s : RawSource) (bad : context k.locality = none) :
    tuple k s = none := by
  simp [tuple, bad]

/-! ### `validRouteKey`: fixed-sink conjuncts -/

/-- A valid fixed-sink Request key has a method in `1..0x7fff` and some authority result
for the sink. Its instance ID is positive and its resource is nonnegative, with natural
value equal to the method. These projections alone do not establish full normalization. -/
theorem validRouteKey_request_sound (m : Nat) (dest : RawSource) (loc : Locality)
    (h : validRouteKey ⟨.request, m, some dest, loc⟩ = true) :
    1 ≤ m ∧ m ≤ 0x7fff ∧ (∃ name, authority dest.authority = some name) ∧
      1 ≤ dest.instanceId ∧ 0 ≤ dest.resource ∧ dest.resource.toNat = m := by
  unfold validRouteKey at h
  cases hc : context loc with
  | none => simp [hc] at h
  | some ctx =>
    simp only [hc] at h
    split at h
    · rename_i c hn
      obtain ⟨⟨-, hi, -, hr⟩, name, ha, rfl⟩ := normalized_fields ctx dest c hn
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.1.1, h.1.2, ⟨name, ha⟩, hi, hr, h.2.2⟩
    · simp at h

/-- A fixed-sink Request key whose sink authority fails canonicalization is refused even
when the method number is in range. -/
theorem validRouteKey_request_bad_sink (m : Nat) (dest : RawSource) (loc : Locality)
    (bad : authority dest.authority = none) :
    validRouteKey ⟨.request, m, some dest, loc⟩ = false := by
  cases h : validRouteKey ⟨.request, m, some dest, loc⟩ with
  | false => rfl
  | true =>
    obtain ⟨-, -, ⟨name, ha⟩, -⟩ := validRouteKey_request_sound m dest loc h
    rw [bad] at ha
    cases ha

/-- A valid fixed-sink Notification key has a topic in `0x8000..0xfffe`. The sink has
some authority result, a positive instance ID and a resource equal to zero. -/
theorem validRouteKey_notification_sound (t : Nat) (dest : RawSource) (loc : Locality)
    (h : validRouteKey ⟨.notification, t, some dest, loc⟩ = true) :
    0x8000 ≤ t ∧ t < 0xffff ∧ (∃ name, authority dest.authority = some name) ∧
      1 ≤ dest.instanceId ∧ dest.resource = 0 := by
  unfold validRouteKey at h
  cases hc : context loc with
  | none => simp [hc] at h
  | some ctx =>
    simp only [hc] at h
    split at h
    · rename_i c hn
      obtain ⟨⟨-, hi, -, hr⟩, name, ha, rfl⟩ := normalized_fields ctx dest c hn
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.1.1, h.1.2, ⟨name, ha⟩, hi, by omega⟩
    · simp at h

end UPProtocol.Wires.E2E
