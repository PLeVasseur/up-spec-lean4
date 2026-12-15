import UPProtocol.Spec.Profile.Wires.Identity
import UPProtocol.Thm.Wires.Identity

/-!
# Profile E2E receiving-route declaration proofs

Proves (profile layer):
* `validateTagged` agrees identically with neutral `validate` on every plan.
* Every receiving-plan refusal preserves `rp.receivingRole`.
* Every sender-relation refusal preserves its tagged `.senderRelation role` origin and
  `sendingRole = some role` for arbitrary `role : String`, including `"receiver"`.

## Main theorems

* `validate_tagged_agrees`, `validate_receiving_preserves_role`,
  `validate_receiving_empty_invalid_rejected`, `validate_receiving_preserves_relation_origin`,
  `validate_receiving_sender_missing_locality_preserves_role`.
-/

namespace UPProtocol.Profile.Wires.Identity

open UPProtocol.Wires.E2E

/-- `checkRelationTagged` agrees identically with neutral `checkRelation` on every relation. -/
theorem check_relation_tagged_agrees (p : Plan) (r : Relation) :
    (checkRelationTagged p r).mapError Prod.snd = checkRelation p r := by
  unfold checkRelationTagged checkRelation
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw, Except.mapError]
  by_cases hRoute : {r.key with locality := p.key.locality} ≠ p.key
  · simp [hRoute]
  simp only [hRoute, ↓reduceIte]
  by_cases hMiss : r.key.locality = .missing
  · simp [hMiss]
  simp only [hMiss, ↓reduceIte]
  cases hPeer : context r.key.locality with
  | none => simp
  | some peer =>
    simp only
    cases hHere : context p.key.locality with
    | none => simp
    | some here =>
      simp only
      by_cases hReq : required p.key r.sender = true
      · simp only [hReq, ↓reduceIte]
        cases hAuthP : authorityAgreement p.configured p.key.locality with
        | error why => simp
        | ok bP =>
          cases bP with
          | false => simp
          | true =>
            simp only
            cases hAuthR : authorityAgreement r.configured r.key.locality with
            | error why => simp
            | ok bR =>
              cases bR with
              | false => simp
              | true =>
                simp only
                by_cases hConf : peer ≠ here
                · simp [hConf]
                simp only [hConf, ↓reduceIte]
                by_cases hRes :
                    (if (p.key.kind == .request) = true then
                      (p.key.sink.map RawSource.resource).getD 0
                    else r.sender.resource) ≠ p.key.resource
                · simp [hRes]
                simp only [hRes, ↓reduceIte]
                cases hDer : deriveID r.key r.sender <;> simp
      · simp only [hReq, Bool.false_eq_true, ↓reduceIte]
        by_cases hRes :
            (if (p.key.kind == .request) = true then
              (p.key.sink.map RawSource.resource).getD 0
            else r.sender.resource) ≠ p.key.resource
        · simp [hRes]
        simp only [hRes, ↓reduceIte]
        cases hDer : deriveID r.key r.sender <;> simp

/-- `collectIDsTagged` agrees identically with neutral `collectIDs` on every sender list. -/
theorem collect_ids_tagged_agrees (p : Plan) (seen : List RawSource) (ids : List Nat)
    (rs : List Relation) :
    (collectIDsTagged p seen ids rs).mapError Prod.snd = collectIDs p seen ids rs := by
  induction rs generalizing seen ids with
  | nil => rfl
  | cons r rs ih =>
    unfold collectIDsTagged collectIDs
    have hRel := check_relation_tagged_agrees p r
    cases hT : checkRelationTagged p r with
    | error e =>
      rw [hT] at hRel
      simp [Except.mapError] at hRel
      simp [← hRel, Except.mapError, Bind.bind, Except.bind]
    | ok n =>
      rw [hT] at hRel
      simp [Except.mapError] at hRel
      simp only [← hRel, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
      by_cases hDup : r.sender ∈ seen
      · simp [hDup, Except.mapError]
      simp only [hDup, ↓reduceIte]
      by_cases hCol : n ∈ ids
      · simp [hCol, Except.mapError]
      simp only [hCol, ↓reduceIte]
      exact ih (r.sender :: seen) (n :: ids)

/-- `validateTagged` agrees identically with neutral `validate` on every plan. -/
theorem validate_tagged_agrees (p : Plan) :
    (validateTagged p).mapError Prod.snd = validate p := by
  unfold validateTagged validate
  by_cases hMiss : p.key.locality = .missing
  · simp [hMiss, Except.mapError]
  simp only [hMiss, ↓reduceIte]
  by_cases hCtx : (context p.key.locality).isNone = true
  · simp [hCtx, Except.mapError]
  simp only [hCtx, Bool.false_eq_true, ↓reduceIte]
  by_cases hValid : validRouteKey p.key = true
  · simp only [hValid, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split
    · cases authorityAgreement p.configured p.key.locality with
      | error => rfl
      | ok b => cases b; rfl; exact collect_ids_tagged_agrees p [] [] p.senders
    · exact collect_ids_tagged_agrees p [] [] p.senders
  · simp [hValid, Except.mapError]

/-- Every receiving-plan validation refusal preserves `rp.receivingRole`. -/
theorem validate_receiving_preserves_role (rp : ReceivingPlan) (iss : ReceivingIssue)
    (err : validateReceiving rp = .error iss) :
    iss.receivingRole = rp.receivingRole := by
  unfold validateReceiving at err
  split at err
  · contradiction
  · cases err; rfl

/-- An invalid route key with an empty sender roster is rejected with `rp.receivingRole`
named and `.receiver` origin. -/
theorem validate_receiving_empty_invalid_rejected (rp : ReceivingPlan)
    (hLoc : rp.plan.key.locality ≠ .missing)
    (hCtx : (context rp.plan.key.locality).isSome = true)
    (hBad : validRouteKey rp.plan.key = false) :
    validateReceiving rp =
      .error ⟨rp.plan.key, rp.receivingRole, none,
        rp.plan.senders.head?.map Relation.sender, .invalidTuple, .receiver,
        rp.plan.senders.map Relation.sender⟩ := by
  have hVal := empty_invalid_route_rejected rp.plan hLoc hCtx hBad
  have hNone : (context rp.plan.key.locality).isNone = false := by
    cases hc : context rp.plan.key.locality <;> simp_all
  have hOrig : issueOrigin rp.plan = .receiver := by
    unfold issueOrigin validateTagged
    simp [hLoc, hNone, hBad]
  unfold validateReceiving
  split
  · rename_i _ hOk; rw [hVal] at hOk; contradiction
  · rename_i iss hErr
    rw [hVal] at hErr
    cases hErr
    simp [hOrig, IssueOrigin.sendingRole]

/-- Every sender-relation refusal preserves both its tagged `.senderRelation role` origin and
its exact `sendingRole = some role` for arbitrary `role : String` (including `"receiver"`). -/
theorem validate_receiving_preserves_relation_origin (rp : ReceivingPlan) (role : String)
    (iss : Issue) (hTag : validateTagged rp.plan = .error (.senderRelation role, iss)) :
    validateReceiving rp =
      .error ⟨iss.route, rp.receivingRole, some role, iss.sender, iss.problem,
        .senderRelation role, iss.affectedSenders⟩ := by
  have hVal : validate rp.plan = .error iss := by
    have hAg := validate_tagged_agrees rp.plan
    rw [hTag] at hAg
    simpa [Except.mapError] using hAg.symm
  have hOrig : issueOrigin rp.plan = .senderRelation role := by
    simp [issueOrigin, hTag]
  unfold validateReceiving
  split
  · rename_i _ hOk; rw [hVal] at hOk; contradiction
  · rename_i iss' hErr
    rw [hVal] at hErr
    cases hErr
    simp [hOrig, IssueOrigin.sendingRole]

/-- A missing locality on a first sending relation preserves the relation's arbitrary role
label (even when literally `"receiver"`), the receiving role, and the offending sender. -/
theorem validate_receiving_sender_missing_locality_preserves_role
    (recvRole sendRole : String) (k : RouteKey) (cfg : Configured) (r : Relation)
    (rest : List Relation)
    (hLoc : k.locality ≠ .missing)
    (hCtx : (context k.locality).isSome = true)
    (hKey : validRouteKey k = true)
    (hSink : k.sink.any (fun dest => dest.authority.isEmpty) = true →
      authorityAgreement cfg k.locality = .ok true)
    (hRole : r.role = sendRole)
    (hSameRoute : {r.key with locality := k.locality} = k)
    (hMiss : r.key.locality = .missing) :
    validateReceiving ⟨recvRole, ⟨k, r :: rest, cfg⟩⟩ =
      .error ⟨k, recvRole, some sendRole, some r.sender, .missingLocality,
        .senderRelation sendRole, [r.sender]⟩ := by
  have hNone : (context k.locality).isNone = false := by
    cases hc : context k.locality <;> simp_all
  refine validate_receiving_preserves_relation_origin
    ⟨recvRole, ⟨k, r :: rest, cfg⟩⟩ sendRole
    ⟨k, sendRole, some r.sender, .missingLocality, [r.sender]⟩ ?_
  unfold validateTagged collectIDsTagged checkRelationTagged
  by_cases empty : k.sink.any (fun dest => dest.authority.isEmpty) = true
  · simp [hLoc, hNone, hKey, empty, hSink empty, hSameRoute, hMiss, hRole, Bind.bind,
      Except.bind, throw, throwThe, MonadExceptOf.throw]
  · simp [hLoc, hNone, hKey, empty, hSameRoute, hMiss, hRole, Bind.bind,
      Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- The profile preserves the entire neutral diagnostic, independent of any role spelling. -/
theorem receiving_affected_exact (rp : ReceivingPlan) (i : Issue) (e : ReceivingIssue)
    (bad : validate rp.plan = .error i) (err : validateReceiving rp = .error e) :
    e.affectedSenders = i.affectedSenders ∧ e.problem = i.problem ∧ e.sender = i.sender := by
  unfold validateReceiving at err
  split at err <;> simp_all
  subst e; simp

/-- Missing or invalid shared locality names exactly the declared sources, under any permutation. -/
theorem locality_coverage (rp : ReceivingPlan) (e : ReceivingIssue) (rs : List Relation)
    (perm : rp.plan.senders.Perm rs)
    (bad : (context rp.plan.key.locality).isNone = true)
    (err : validateReceiving rp = .error e) (s : RawSource) :
    e.origin = .receiver ∧ e.sendingRole = none ∧
    (s ∈ e.affectedSenders ↔ ∃ r ∈ rs, r.sender = s) := by
  have origin : issueOrigin rp.plan = .receiver := by
    unfold issueOrigin validateTagged
    by_cases missing : rp.plan.key.locality = .missing
    · simp [missing]
    · simp [missing, bad]
  have eq : e.affectedSenders = rp.plan.senders.map Relation.sender := by
    by_cases missing : rp.plan.key.locality = .missing
    · exact (receiving_affected_exact rp _ e
        (missing_locality_names_all_senders _ missing) err).1
    · exact (receiving_affected_exact rp _ e
        (invalid_locality_names_all_senders _ missing bad) err).1
  rw [eq, (perm.map Relation.sender).mem_iff, List.mem_map]
  unfold validateReceiving at err
  split at err
  · contradiction
  · cases err; simp [origin, IssueOrigin.sendingRole]

/-! ## Executable verification checks (`LRC-12` / `03:W15` / `05:E05-18`) -/

private def sampleKey : RouteKey := ⟨.publish, 0x8001, none, .explicitNone⟩
private def sampleSrc : RawSource := ⟨"pub.example", 1, 1, 1, 0x8001⟩
private def receiverLabelledSender : Relation :=
  ⟨"receiver", sampleSrc, {sampleKey with locality := .missing}, .unconfigured⟩
private def publisherLabelledSender : Relation :=
  ⟨"publisher", sampleSrc, {sampleKey with locality := .missing}, .unconfigured⟩

#guard match validateReceiving
    ⟨"sub-role", ⟨sampleKey, [receiverLabelledSender], .unconfigured⟩⟩ with
  | .error iss =>
      iss.receivingRole == "sub-role" &&
      iss.sendingRole == some "receiver" &&
      iss.origin == .senderRelation "receiver" &&
      iss.sender == some sampleSrc &&
      iss.problem == .missingLocality
  | .ok _ => false

#guard match validateReceiving
    ⟨"sub-role", ⟨sampleKey, [publisherLabelledSender], .unconfigured⟩⟩ with
  | .error iss =>
      iss.receivingRole == "sub-role" &&
      iss.sendingRole == some "publisher" &&
      iss.origin == .senderRelation "publisher" &&
      iss.problem == .missingLocality
  | .ok _ => false

#guard match validateReceiving
    ⟨"sub-role", ⟨{sampleKey with locality := .missing},
      [publisherLabelledSender], .unconfigured⟩⟩ with
  | .error iss =>
      iss.receivingRole == "sub-role" &&
      iss.sendingRole == none &&
      iss.origin == .receiver &&
      iss.problem == .missingLocality
  | .ok _ => false

private def emptyRel (n : Nat) : Relation :=
  ⟨"source", ⟨"", n, 1, 1, 0x8001⟩, sampleKey, .unconfigured⟩

private def sharedFault (rs : List Relation) (loc : Locality) (cause : Problem) : Bool :=
  let plan : Plan := ⟨sampleKey, rs, .unconfigured⟩
  (validate plan).isOk &&
    match validateReceiving ⟨"R", {plan with key.locality := loc}⟩ with
    | .ok _ => false
    | .error e => e.origin == .receiver && e.receivingRole == "R" && e.sendingRole.isNone &&
        e.affectedSenders == rs.map Relation.sender && e.problem == cause

#guard sharedFault [emptyRel 1, emptyRel 2] .missing .missingLocality
#guard sharedFault [emptyRel 2, emptyRel 1] .missing .missingLocality
#guard sharedFault [emptyRel 2, emptyRel 1] (.named "") .invalidLocality
#guard sharedFault [] .missing .missingLocality
#guard match validateReceiving
    ⟨"R", ⟨sampleKey, [emptyRel 1, receiverLabelledSender], .unconfigured⟩⟩ with
  | .error e => e.affectedSenders == [sampleSrc] && e.origin == .senderRelation "receiver"
  | .ok _ => false

private def emptySink (kind : UMessageType) (resource dest : Nat) : Bool :=
  let k : RouteKey := ⟨kind,resource,some ⟨"",1,1,1,dest⟩,.explicitNone⟩
  match validateReceiving ⟨"R",⟨k,[],.name "local"⟩⟩ with
  | .error e => e.origin == .receiver && e.receivingRole == "R" && e.route == k &&
      e.affectedSenders.isEmpty && e.problem == .authorityMismatch
  | .ok _ => false
#guard emptySink .request 1 1 && emptySink .notification 0x8001 0

end UPProtocol.Profile.Wires.Identity
