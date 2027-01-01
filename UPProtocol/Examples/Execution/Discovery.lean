-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Thm.Execution.Discovery

/-!
# Executable ground tests and concrete regressions for `UPProtocol.Thm.Execution.Discovery`

Relocated from `UPProtocol.Thm.Execution.Discovery` so `UPProtocol/Thm/` holds strictly symbolic parameterized theorems.
-/

namespace UPProtocol

namespace Execution

namespace Discovery

section QueryProofs
variable {q : Query} {now budget : Nat} {es : List Entry} {path : List Level}
  {hook : Entry → Option Renewal} {xs : List Item} {e f : Entry} {y : Item}

private theorem success (h : resolveWith hook q now es budget path = .data xs) :
    (∀ x ∈ select q now es path, assessable q x.item = true) ∧
    xs = (sources hook q now budget es path).filterMap (emit now) := by
  unfold resolveWith at h
  dsimp only at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  next ha =>
    split at h <;> try contradiction
    split at h <;> try contradiction
    exact ⟨by simpa using ha, (Result.data.inj h).symm⟩

end QueryProofs

namespace Controls

private def ha : Host := ⟨"a", by decide⟩

private def hb : Host := ⟨"b", by decide⟩

private def hc : Host := ⟨"c", by decide⟩

private def leaf : Site := { host := ha, parent := some hb }

private def domain : Site := { host := hb, parent := some hc }

private def central : Site := { host := hc, parent := none }

private def parent : Site := { host := hb, parent := none }

private def a : Topic :=
  ⟨⟨"a", 1, 1, 1, 32768⟩, 32768, "A", "Event", ["front"], some 1, 0⟩

private def b : Topic :=
  { a with uri := { a.uri with resource := 32769 }, id := 32769, name := "B" }

private def otherHost : Topic := { a with uri := { a.uri with host := "b" } }

private def denied : Topic := { a with permission := some 0 }

private def svc : Uri := { a.uri with resource := 0 }

private def remote : Uri := { svc with host := "b" }

private def method : Uri := { svc with resource := 1 }

private def localSvc : Uri := { svc with host := "" }

private def wildcard : Uri := ⟨"*", 1, 65535, 255, 65535⟩

private def findQ : Query :=
  { site := leaf, policy := fun _ => .visible, method := .find, pattern := some wildcard
    recursive := true, permitted := true, level := 1, ttl := 500 }

private def topics : Query := { findQ with method := .topics }

private def cap := { topics with maxLevel := 3 }

#guard allowed cap (.topic { a with permission := some 3 }) && allowed cap (.topic a)

#guard allowed { cap with level := 3 } (.topic { a with permission := none })

#guard !allowed { cap with level := 4 } (.topic { a with permission := none })

#guard !allowed cap (.topic denied) && allowed { cap with level := 0 } (.topic denied)

#guard !allowed cap (.topic { a with permission := some 4 })

private def own (x : Topic) (writer := 1) (seq := 0) : Entry :=
  fromParent 0 0 0 (.topic x) .localAuth seq writer none writer

private def service (u : Uri) : Entry := fromParent 0 0 0 (.service u) .localAuth

private def recQ : Query := { topics with parentReconciliation := true }

private def hit := service svc

private def inventoryA := [hit, own a, own b, service method, hit]

private def d (child server : Host) (m : Method) (t ttl : Nat) : Dispatch :=
  ⟨child, server, m, some wildcard, t, ttl⟩

private def answer (site : Site) (rows : List Entry) (grant : Dispatch) (full : Bool) : Level :=
  ⟨site, rows, ⟨grant, full⟩, none⟩

private def finish (s : Search) (t := 0) : Option Result := (visit s t (.finish)).result

private def lookup (uri : Uri) (rows : List Entry) : Option Result :=
  finish (start { findQ with recursive := false, pattern := some uri } 0 rows)

private def queryParent (q : Query) (rows : List Entry) (full : Bool) : Search :=
  visit (start q 0 [hit]) 1 (.root (answer parent rows (d ha hb .find 0 500) full))

private def mixed (v : Visibility) (now : Nat := 1) : Option Result :=
  let query := { findQ with policy := fun u => if u == remote then v else .visible }
  finish (queryParent query [service remote] true) now

-- One deployed service, two topics, a method and a duplicate instance.
#guard lookup svc inventoryA == some (.data [.service svc])

#guard lookup wildcard inventoryA == some (.data [.service svc])

#guard lookup method inventoryA == some (.error .notFound)

#guard lookup wildcard [service method, own a, own b] == some (.error .notFound)

#guard lookup localSvc [service localSvc] == some (.data [.service localSvc])

#guard lookup svc [service localSvc, hit] == some (.data [.service svc])

#guard lookup wildcard [service wildcard] == some (.error .notFound)

#guard lookup { svc with service := 0 } [service { svc with service := 0 }] ==
  some (.data [.service { svc with service := 0 }])

-- Two different levels and every policy disposition, including whole-call failure.
#guard mixed .visible == some (.data [.service svc, .service remote])

#guard mixed .restricted == some (.data [.service svc])

#guard mixed .unavailable == some (.error .unavailable)

#guard mixed .unavailable 501 == some (.error .deadlineExceeded)

#guard finish (queryParent { findQ with policy := fun _ => .restricted }
  [service remote] true) 1 == some (.error .permissionDenied)

#guard finish (queryParent { findQ with policy := fun u =>
  if u == remote then .unavailable else .restricted } [service remote] true) 1 ==
    some (.error .unavailable)

-- Equality, first-late, lost reply, clock failure, and local checked validation.
private def wildcardType : Query :=
  { findQ with pattern := some { svc with service := 65535 }, recursive := false }

private def blocked : Query := { findQ with permitted := false }

private def call := invoke blocked 2 0 svc [1]

private def handler : UCode :=
  match (start blocked 0 [hit]).result with
  | some (.error c) => c
  | _ => .unknown

private def denialAt (t : Nat) (peer := true) : Rpc.Action :=
  match call with
  | .error _ => .poll
  | .ok slot =>
    match slot.request with
    | none => .poll
    | some request =>
      match Rpc.answer .unsupported request .record (.failure { code := handler } false) with
      | none => .poll
      | some response =>
        let packet : Rpc.ResponseCopy := ⟨1, response, .absent, some 1, some t⟩
        .response ⟨packet, ⟨request, slot.tenure, t, packet, ⟨true, true, peer, true⟩,
          .unchecked⟩⟩

#guard stub wildcardType == none && (start wildcardType 0 []).result ==
  some (.error .invalidArgument)

#guard stub { findQ with pattern := some svc } == some .invalidArgument

#guard stub { topics with pattern := some a.uri } == none

#guard stub { wildcardType with pattern := none } == some .invalidArgument

#guard stub { topics with pattern := some { a.uri with instanceId := 0 } } ==
  some .invalidArgument

#guard stub blocked == none && handler == .permissionDenied && committed call == none

#guard committed (observe call 500 (denialAt 500)) ==
  some (Rpc.Delivery.ofUCode .permissionDenied)

#guard committed (observe call 500 (denialAt 500 false)) == none

#guard committed (observe call 500 .poll) == none

#guard committed (observe call 501 (denialAt 501)) ==
  some (Rpc.Delivery.ofUCode .deadlineExceeded)

#guard committed (observe (observe call 500 .poll) 501 .poll) ==
  some (Rpc.Delivery.ofUCode .deadlineExceeded)

#guard committed (observe call 10 .clockFailed) == some (Rpc.Delivery.ofUCode .deadlineExceeded)

#guard committed (observe (observe call 500 (denialAt 500)) 510 .clockFailed) ==
  some (Rpc.Delivery.ofUCode .permissionDenied)

-- Both reply constructors, explicit assurance, child identity and three-level merge.
#guard (queryParent findQ [] false).result == some (.error .unavailable)

#guard (queryParent findQ [service remote] false).result == some (.error .unavailable)

#guard (visit (start findQ 0 [hit]) 1
  (.parent (answer domain [] (d ha hb .find 0 500) false))).result == some (.error .unavailable)

#guard (visit (start findQ 0 [hit]) 1
  (.parent (answer domain [hit] (d ha hb .find 0 500) false))).result ==
    some (.error .unavailable)

#guard (visit (start findQ 0 [hit]) 1 (.root (answer parent [] (d hc hb .find 0 500) true))).result
  == some (.error .unavailable)

#guard finish (queryParent findQ [service localSvc] true) 1 ==
  some (.data [.service svc, .service remote])

private def middle (rows : List Entry) : Search :=
  visit (start topics 0 rows) 10 (.parent (answer domain [own denied 5] (d ha hb .topics 0 500)
    true))

private def three (rows : List Entry) : Search :=
  visit (middle rows) 20 (.root (answer central [own a 0] (d hb hc .topics 10 490) true))

#guard finish (three []) 21 == some (.error .permissionDenied)

#guard finish (three [own a 7]) 21 == some (.data [.topic a])

#guard finish (three [own b]) 21 == some (.data [.topic b])

#guard (three []).consumedDispatches == [d ha hb .topics 0 500, d hb hc .topics 10 490]

#guard outbound (middle []) == some (d hb hc .topics 10 490)

#guard outbound (start { topics with ttl := 0xffffffff } 0 [] 1) ==
  some (d ha hb .topics 0 0xffffffff)

#guard outbound (start topics 499 [] 0) == some (d ha hb .topics 499 1)

#guard (start topics 500 [] 0).result == some (.error .deadlineExceeded)

#guard (visit (start topics 499 [] 0) 500
  (.parent (answer domain [] (d ha hb .topics 499 1) true))).result ==
    some (.error .deadlineExceeded)

#guard finish (visit (start topics 499 [own a] 0) 500
  (.root (answer parent [] (d ha hb .topics 499 1) true))) 500 == some (.data [.topic a])

#guard (visitTimed (start topics 0 []) (some 500) (.finish)).result == none

#guard (visitTimed (start topics 0 []) none (.finish)).result == some (.error .deadlineExceeded)

#guard (visit (start topics 0 [own a]) 1 (.failure false)).result == some (.error .unavailable)

#guard (visit (start topics 0 [own a]) 1 (.failure true)).result == some (.error .deadlineExceeded)

-- Finite origin, independent residence, local vs upstream renewal and scope.
private def short : Entry :=
  fromParent 0 0 0 (.topic { a with ttl := 1 }) .childReplicated 2 7 none 7

private def renewed : Entry :=
  fromParent 501 501 0 (.topic { a with ttl := 5 }) .childReplicated 3 7 none 7

private def cached : Entry := fromParent 0 0 5000 (.topic { a with ttl := 1 })

private def parentCopy : Entry := fromFreshParent 501 501 1000 (.topic { a with ttl := 5 })

private def wideQ : Query := { topics with recursive := false, ttl := 2000 }

private def localRenew (entry : Entry) : Option Result :=
  (visit (start wideQ 0 [short, own b]) 501 (.finish fun _ => some (.branch entry))).result

private def recRead : Query := { recQ with ttl := 2000 }

private def viaParent (request : Dispatch) (full : Bool) : Option Result :=
  let first := start { topics with ttl := 2000 } 0 [cached]
  let done := visit first 1 (.root (answer parent [] (d ha hb .topics 0 2000) true))
  (visit done 501 (.finish fun _ => some (.upstream ⟨request, full⟩ parentCopy))).result

private def refreshGrant := d ha hb .topics 501 1499

private def long : Entry := fromParent 0 0 0 (.topic { a with ttl := 60 }) .localAuth

#guard finish (start wideQ 0 [long]) 1 == some (.data [.topic { a with ttl := 59 }])

#guard finish (start wideQ 60000 [long]) 60000 == some (.error .notFound)

#guard finish (start wideQ 0 [{ long with metadataUntil := none }]) 1 == some (.error .notFound)

#guard finish (start wideQ 0 [{ long with metadataUntil := some 60001 }]) 1 ==
  some (.error .notFound)

#guard exportTopic 1 { a with ttl := 60 } none == none

#guard !fresh 500 (fromParent 0 400 500 (.topic { a with ttl := 60 }))

#guard !fresh 399 (fromParent 0 400 500 (.topic a))

#guard finish (start wideQ 400 [fromParent 0 400 500 (.topic { a with ttl := 60 })]) 400 ==
  some (.data [.topic { a with ttl := 59 }])

#guard finish (start wideQ 400 [fromParent 0 400 500 (.topic a)]) 400 == some (.data [.topic a])

#guard !fresh 1200 (fromParent 0 10 5000 (.topic { a with ttl := 60 }) .parentCached 0 0
  (some 1200))

#guard finish (start wideQ 0 [short, own b]) 501 == some (.error .unavailable)

#guard finish (start { wideQ with ttl := 501 } 0 [short]) 501 == some (.error .deadlineExceeded)

#guard localRenew renewed == some (.data [.topic { a with ttl := 5 }, .topic b])

#guard localRenew { renewed with branchPriority := 0, updateSeq := 1 } == some (.error .unavailable)

#guard !refreshEligible short { renewed with branchPriority := 0, updateSeq := 1 }

#guard localRenew { renewed with updateSeq := 1 } == some (.error .unavailable)

#guard localRenew { renewed with updateSeq := 2 } == some (.error .unavailable)

#guard localRenew { renewed with metadataUntil := none } == some (.error .unavailable)

#guard localRenew { renewed with item := .topic { denied with ttl := 5 } } ==
  some (.data [.topic b])

#guard localRenew { renewed with received := 502 } == some (.error .unavailable)

#guard localRenew { renewed with item := .topic b } == some (.error .unavailable)

#guard localRenew { renewed with item := .service svc } == some (.error .unavailable)

#guard localRenew { renewed with writer := 8, branchPriority := 8 } == some (.error .unavailable)

#guard localRenew { renewed with writer := 6, branchPriority := 6, updateSeq := 1 } ==
  some (.data [.topic { a with ttl := 5 }, .topic b])

#guard viaParent refreshGrant false == some (.error .unavailable)

#guard viaParent { refreshGrant with child := hc } true == some (.error .unavailable)

#guard viaParent refreshGrant true == some (.data [.topic { a with ttl := 5 }])

#guard resolveWith (fun _ => some (.upstream ⟨refreshGrant, true⟩ parentCopy)) wideQ 501
  [cached] 1499 == .error .unavailable

#guard resolveWith (fun _ => some (.upstream ⟨refreshGrant, true⟩ parentCopy)) recRead 501
  [short] 1499 == .error .unavailable

#guard resolveWith (fun _ => some (.branch parentCopy)) wideQ 501 [cached] 1499 ==
  .error .unavailable

#guard resolveWith (fun _ => some (.branch renewed)) recRead 501 [short] 1499 ==
  .data [.topic { a with ttl := 5 }]

#guard resolveWith (fun _ => none) wideQ 501 [{ hit with untilMs := some 500 }] 1499 ==
  .error .notFound

#guard resolve recRead 501 [cached, own b] 1499 == .data [.topic b]

#guard resolve recRead 501 [cached] 1499 == .error .notFound

#guard finish (start recRead 0 [cached, { short with untilMs := some 500 }]) 501 ==
  some (.error .notFound)

#guard finish (start { recRead with recursive := false } 0 [cached]) 1 == some (.error .notFound)

#guard finish (start wideQ 0 [cached]) 1 == some (.error .unavailable)

#guard finish (start recQ 0 [own denied 3 2, own a 3 1]) == some (.error .permissionDenied)

#guard finish (start recQ 0 [own a 3 1, own denied 3 2]) == some (.error .permissionDenied)

#guard finish (start recQ 0 [own a 3 1, own denied 3 1]) == some (.error .unavailable)

#guard finish (start recQ 0 [own denied 3, own a 8 20]) == some (.error .permissionDenied)

#guard finish (start recQ 0 [own a 8 20, own denied 3]) == some (.error .permissionDenied)

private def bare : Topic := { a with uri := { a.uri with host := "" } }

private def grantA : Entry := { own bare with provenance := .directGrantee }

#guard finish (start { recQ with pattern := some a.uri } 0 [grantA]) == some (.data [.topic a])

#guard finish (start { recQ with pattern := some otherHost.uri } 0 [grantA]) ==
  some (.error .notFound)

#guard finish (start { findQ with interNode := true, recursive := false } 0 [service localSvc]) ==
  some (.data [.service svc])

#guard (upwardReplicate leaf 0 [hit, grantA, cached, own otherHost]).map Entry.item ==
  [.topic a, .topic otherHost]

#guard (upwardReplicate leaf 0 [hit, own { a with id := 0 }, cached]).isEmpty

#guard (upwardWinner leaf 0 bare.uri [grantA]).map Entry.key == some a.uri

#guard (upwardWinner parent 0 bare.uri [grantA]).map Entry.key == some otherHost.uri

#guard (upwardWinner parent 0 a.uri [own a]).map Entry.key == some a.uri

-- Cover all combinations of independent wildcard fields with an actual completed query.
private def patternAt (i : Nat) : Uri :=
  ⟨if i.testBit 0 then "*" else "a", if i.testBit 1 then 65535 else 1,
    if i.testBit 2 then 65535 else 1, if i.testBit 3 then 255 else 1,
    if i.testBit 4 then 65535 else 32768⟩

#guard (List.range 32).all fun i =>
  finish (start { wideQ with pattern := some (patternAt i) } 0 [own a]) == some (.data [.topic a])

#guard !matchesItem { wideQ with pattern := some { wildcard with instanceId := 2 } } (.topic a)

#guard !matchesItem { wideQ with pattern := some { wildcard with service := 2 } } (.topic a)

-- Own-slice deletion, grant qualification, ordered replacement and root writes.
private def emptyNode : Registry := { site := leaf }

private def root : Registry := { site := parent }

private def child : Writer := ⟨7, ["a", "b"], true, false⟩

private def child2 : Writer := { child with id := 8 }

private def grantee : Writer := ⟨9, ["a"], false, true⟩

private def untrusted : Writer := { child with directChild := false }

private def push (s : Registry) (w : Writer) (t : Nat) (x : Topic) :=
  (replicate true w t none [.put x] s).2

private def remove (s : Registry) (w : Writer) (t : Nat) (k : Uri) :=
  (replicate true w t (some 0) [⟨k, none⟩] s).2

private def status (m : Mutation) : UCode :=
  match m.1 with
  | .ok _ => .ok
  | .error c => c

private def staleInfo : Write := ⟨a.uri, some { a with id := 2, ttl := 999 }⟩

private def twoChildren := push (push emptyNode child 0 a) child2 0 a

private def mixedDelete (atomic : Bool) : Mutation :=
  replicate atomic child 1 (some 0) [staleInfo, ⟨b.uri, none⟩] twoChildren

private def localGrant := push emptyNode grantee 0 bare

private def badBatch (w : Writer) (xs : List Write) (del : Bool := false) : Bool :=
  let r := replicate false w 1 (if del then some 0 else none) xs twoChildren
  status r == .invalidArgument && r.2.rows == twoChildren.rows && r.2.upward == twoChildren.upward
    && r.2.revisions == twoChildren.revisions

#guard badBatch child [] && badBatch child [] true

#guard badBatch child [.put a, .put bare] && badBatch child [⟨bare.uri, none⟩] true

#guard badBatch { child with authorities := [""] } [.put bare]

#guard badBatch child [.put a, .put a] && badBatch child [.put a, staleInfo] true

#guard badBatch child [.put a, .put denied] && badBatch child [staleInfo]

#guard badBatch child [⟨a.uri, none⟩] && badBatch child [.put b, staleInfo]

#guard badBatch child [⟨wildcard, none⟩] true && badBatch child [⟨svc, none⟩] true

#guard badBatch grantee [.put bare, .put a]

#guard status (replicate true child 1 (some 0) [staleInfo] twoChildren) == .ok

#guard status (replicate true child 1 (some 0) [staleInfo] emptyNode) == .notFound

#guard status (replicate true child 1 (some 0) [⟨a.uri, none⟩] twoChildren) == .ok

#guard status (replicate true untrusted 1 (some 0) [⟨b.uri, none⟩] twoChildren) == .permissionDenied

#guard status (mixedDelete true) == .notFound && (mixedDelete true).2.rows == twoChildren.rows

#guard status (mixedDelete false) == .notFound && (mixedDelete false).2.rows.map Row.child == [8]

#guard status (replicate true child 2 (some 0) [staleInfo] (mixedDelete false).2) == .notFound

#guard (remove twoChildren child 1 a.uri).rows.map Row.child == [8]

#guard localGrant.rows.map Row.info == [a] &&
  localGrant.rows.map Row.provenance == [.directGrantee]

#guard (remove localGrant grantee 1 bare.uri).rows.isEmpty

#guard (remove localGrant grantee 1 a.uri).rows.isEmpty

#guard ((push localGrant child 1 denied).branchWinner 1 a.uri).map Row.info == some a

#guard status (replicate true child 1000 (some 0) [staleInfo]
  (push emptyNode child 0 { a with ttl := 1 })) == .notFound

private def token := beginSync emptyNode 7 hb a.uri

private def oldOk : Refresh := .success token [a] true 1

private def oldMiss : Refresh := .failure token .notFound true

private def newer := push emptyNode child 2 denied

private def deleted := remove newer child 3 a.uri

private def conflict (s : Registry) (reply : Refresh) : Bool :=
  let result := resync true token 4 s reply
  result.rows == s.rows && result.refetch == [(7, a.uri)] && result.upward == s.upward

private def retry := reconcile token 4 newer oldMiss

private def retryToken := beginSync retry 7 hb a.uri

private def independent := push (push emptyNode child2 2 denied) child 2 b

private def firstSync := reconcile token 4 emptyNode oldOk

private def rootPush := push root child 0 a

private def rootSync := reconcile token 4 root oldOk

private def updated := push firstSync child 5 denied

#guard conflict newer oldOk && conflict newer oldMiss

#guard conflict deleted oldOk && conflict deleted oldMiss

#guard conflict (push firstSync child 2 denied) oldOk

#guard conflict (push firstSync child 2 denied) oldMiss

#guard retry.errors == [.notFound] && retryToken.revision == 1

#guard (resync false retryToken 5 { retry with next := fun _ => 999 }
  (.failure retryToken .notFound true)).rows.isEmpty

#guard (resync false retryToken 5 { retry with next := fun _ => 999 }
  (.failure retryToken .notFound true)).refetch.isEmpty

#guard (reconcile retryToken 5 retry oldMiss).rows == newer.rows

#guard (reconcile token 4 independent oldOk).rows.map Row.info == [a, b, denied]

#guard (reconcile token 4 independent oldMiss).rows == independent.rows

#guard (reconcile token 4 localGrant oldMiss).rows == localGrant.rows

#guard (reconcile token 4 independent (.success token [bare] true 2)).errors == [.invalidArgument]

#guard (reconcile token 4 independent (.success token [a, a] true 2)).rows == independent.rows

#guard (reconcile token 4 newer (.failure token .notFound false)).rows == newer.rows

#guard (reconcile token 4 newer (.success token [a] false 1)).errors == [.permissionDenied]

#guard (reconcile token 4 newer (.failure token .unavailable false)).errors == [.unavailable]

#guard (reconcile token 1001 emptyNode (.success token [{ a with ttl := 1 }] true 1)).rows == []

#guard (reconcile token 500 emptyNode (.success token [a] true 1 (some 500))).rows.map Row.expires
  == [some 501]

#guard (resync false token 1 { emptyNode with next := fun _ => 2 } oldOk).rows.isEmpty

#guard (resync true token 1 { emptyNode with next := fun _ => 2 } oldOk).next 8 == 2

#guard rootPush.rows.map Row.info == [a] && rootPush.upward.isEmpty &&
  (rootPush.advertised a.uri).isEmpty

#guard rootSync.rows.map Row.info == [a] && rootSync.upward.isEmpty &&
  (rootSync.advertised a.uri).isEmpty

#guard status (replicate true untrusted 0 none [.put a] root) == .permissionDenied

#guard firstSync.upward == firstSync.rows.map Delta.put &&
  (firstSync.advertised a.uri).isEmpty

#guard updated.upward == updated.rows.map Delta.put && updated.rows.map Row.info == [denied]

#guard newer.upward == newer.rows.map Delta.put

#guard (reconcile retryToken 3 newer (.success retryToken [denied] true 2)).upward == newer.upward

#guard deleted.upward.isEmpty && (deleted.advertised a.uri).isEmpty

-- Actual confirmed history, subsecond suppression, subsequent non-expiry loss and reset.
private def link (s : Registry) : Link := ⟨s, root, child⟩

private def first := push emptyNode child2 0 a

private def sent := (link first).transmit 0 (some 0) 0 a.uri

private def shortToken := beginSync sent.sender child.id hb a.uri

private def shortWin :=
  reconcile shortToken 501 sent.sender (.success shortToken [denied] true 1 (some 1000))

private def withheld := ({ sent with sender := shortWin } : Link).transmit 501 (some 0) 501 a.uri

private def lastLoss := remove withheld.sender child2 1002 a.uri

private def removed := ({ withheld with sender := lastLoss } : Link).transmit 1002 (some 0)
  1002 a.uri

private def failed := ({ link first with writer := untrusted } : Link).transmit 0 (some 0) 0 a.uri

private def losing := push sent.sender { child2 with id := 10 } 1 denied

private def replacementWin := remove losing child2 2 a.uri

private def seeded : Registry :=
  { first with advertised := sent.sender.advertised, sent := sent.sender.sent, upward := [] }

private def expiring := push emptyNode child2 0 { a with ttl := 1 }

private def expires := (link expiring).transmit 0 (some 0) 0 a.uri

#guard (first.advertised a.uri).isEmpty && sent.sender.upward.isEmpty &&
  sent.sender.advertised a.uri == sent.parent.rows && sent.parent.rows.map Row.info == [a]

#guard (shortWin.branchWinner 501 a.uri).map Row.info == some denied

#guard !shortWin.upward.isEmpty && shortWin.advertised a.uri == sent.parent.rows

#guard withheld.sender.advertised a.uri == sent.parent.rows &&
  withheld.parent.rows == sent.parent.rows

#guard withheld.sender.upward == shortWin.upward &&
  withheld.sender.sent a.uri == sent.sender.sent a.uri

#guard lastLoss.upward == [.remove a.uri]

#guard removed.parent.rows.isEmpty && (removed.sender.advertised a.uri).isEmpty &&
  removed.sender.upward.isEmpty && (removed.sender.sent a.uri).isNone

#guard failed.sender.upward == first.upward && (failed.sender.advertised a.uri).isEmpty

#guard losing.upward.isEmpty && replacementWin.upward == replacementWin.rows.map Delta.put

#guard (seeded.reset 1).upward == [.remove a.uri] && (first.reset 1).upward.isEmpty

#guard (expires.sender.reset 1000).upward.isEmpty

#guard !upwardRemovalNeeded expires.sender (expires.sender.reset 1000) 1000 a.uri

#guard (push sent.sender child2 1 denied).upward ==
  [.put (install child2 1 none denied)]

#guard (remove sent.sender child2 1 a.uri).upward == [.remove a.uri]

#guard let gone := remove sent.sender child2 1 a.uri
       let query := beginSync gone 8 hb a.uri
       (resync true query 2 gone (.failure query .notFound true)).upward == [.remove a.uri]

private def finite := install child2 0 (some 2) a

private def delay (bound : Option Nat) (recv : Nat) :=
  propagateDelayed child 0 bound recv root (.put finite)

#guard status (delay (some 0) 1) == .deadlineExceeded && (delay (some 0) 1).2.rows.isEmpty

#guard status (propagate child 0 root (.put finite) (recv := 1)) == .deadlineExceeded

#guard status (delay none 0) == .deadlineExceeded

#guard status (delay (some 1001) 1001) == .deadlineExceeded

#guard (delay (some 1000) 1000).2.rows.map Row.expires == [some 2000]

#guard (delay (some 400) 300).2.rows.map Row.expires == [some 1300]

#guard (delay (some 0) 0).2.rows.map Row.expires == [some 2000]

#guard status (propagateDelayed child 0 none 500 root (.put (install child2 0 none a))) == .ok

#guard status (propagateDelayed child 0 none 500 rootPush (.remove a.uri)) == .ok

#guard let r := (link (push emptyNode child2 0 { a with ttl := 2 })).transmit 0 (some 400) 300 a.uri
       (r.sender.advertised a.uri).map Row.expires == [some 1300] &&
         r.sender.advertised a.uri == r.parent.rows

private def skew := start { topics with ttl := 0xffffffff } 0 [] 1

private def skewLevel := answer domain [] (d ha hb .topics 0 0xffffffff) true

#guard outbound (visit skew 1 (.parent skewLevel)) == some (d hb hc .topics 1 0xfffffffe)

#guard (visit skew 0x100000000 (.parent skewLevel)).result == some (.error .deadlineExceeded)

#guard finish (visit (visit skew 1 (.parent skewLevel)) 2
  (.root (answer central [own a] (d hb hc .topics 1 0xfffffffe) true))) 2 ==
  some (.data [.topic a])

#guard (push emptyNode { grantee with authorities := [""] } 0 bare).rows.map Row.info == [a]

-- Local aliases cannot evade an existing restriction, even when invoked with an empty host.
#guard finish (start { wideQ with hidden := [a.uri], pattern := some bare.uri } 0 [own bare]) ==
  some (.error .permissionDenied)

#guard finish (start
  { findQ with recursive := false, pattern := some localSvc
               policy := fun k => if k == svc then .restricted else .visible }
  0 [service localSvc]) == some (.error .permissionDenied)

#guard (beginSync emptyNode 7 hb bare.uri).pattern == otherHost.uri

#guard upwardRemovalNeeded seeded (seeded.reset 1) 1 bare.uri

#guard (seeded.upwardChanges (seeded.reset 1) 1 [bare.uri]) == [.remove a.uri]

#guard (seeded.upwardChanges (seeded.reset 1) 1 [bare.uri, a.uri]) == [.remove a.uri]

#guard (({ sent with sender := sent.sender.reset 1 } : Link).transmit 1 (some 0) 1 bare.uri).parent
  |>.rows.isEmpty

end Controls

/-- Descriptor equality alone cannot convey a registry-specific payload classification. -/
theorem format_not_encoded :
    let a := Controls.a
    let first := (a, (1 : UInt32))
    let second := (a, (2 : UInt32))
    first.1 = second.1 ∧ first.2 ≠ second.2 ∧
      a ≠ { a with resources := [] } ∧ a ≠ { a with permission := none } := by decide

namespace Audit

private def a : Host := ⟨"a", by decide⟩

private def b : Host := ⟨"b", by decide⟩

private def c : Host := ⟨"c", by decide⟩

private def leaf : Site := { host := a, parent := some b }

private def top : Site := { host := b, parent := none }

private def t : Topic := ⟨⟨"a", 1, 1, 1, 32768⟩, 32768, "T", "X", [], some 1, 0⟩

private def wild : Uri := { t.uri with host := "*" }

private def q : Query :=
  { site := leaf, policy := fun _ => .visible, method := .topics, pattern := some wild
    recursive := true, permitted := true, level := 1, ttl := 2000 }

private def grant (n : Nat) : Dispatch := ⟨a, b, .topics, some wild, n, 2000 - n⟩

private def root (es : List Entry) : Level := ⟨top, es, ⟨grant 0, true⟩, none⟩

private def timed (ttl : UInt32) := fromParent 0 0 0 (.topic {t with ttl}) .localAuth

private def peerT := {t with uri := {t.uri with host := "b"}}

private def atTop (ttl : UInt32) (perm : UInt32 := 1) :=
  fromParent 0 0 0 (.topic {peerT with ttl, permission := some perm}) .localAuth

private def cached := fromParent 0 0 2000 (.topic {t with ttl := 1})

private def done := visit (start q 0 [cached]) 1 (.root (root []))

private def earlierReply := fromFreshParent 0 501 1499 (.topic {t with ttl := 5})

private def staleHook (_ : Entry) := some (Renewal.upstream ⟨grant 501, true⟩ earlierReply)

/-- An earlier response cannot renew a later request. -/
theorem preDispatch : earlierReply.origin < (grant 501).created ∧
    (visit done 501 (.finish staleHook)).result =
      some (.error .unavailable) := by decide +kernel

private def rq := {q with site := top, level := 0, ttl := 1900}

private def learned := fromFreshParent 100 100 1900 (.topic {peerT with ttl := 1})

private def via (rows : List Entry) (r : Entry) :=
  visit (start q 100 rows 0) 100 (.root ⟨top, [r], ⟨grant 100, true⟩, none⟩)

/-- One millisecond after the first floor there is no encodable second left. -/
theorem lostFloor :
    resolve rq 100 [atTop 2] 1900 = .data [.topic {peerT with ttl := 1}] ∧
    emit 101 learned = none ∧
    (visit (via [] (atTop 2)) 101 (.finish)).result =
      some (.error .unavailable) := by decide

private def lateGrant : Dispatch := ⟨a, b, .topics, some wild, 100, 1900⟩

private def shortRoot : Level :=
  ⟨top, [atTop 1 0], ⟨lateGrant, true⟩, none⟩

/-- Even a hidden parent or a higher-ranked local duplicate cannot mask failure. -/
theorem maskedFailure :
    resolve rq 100 [atTop 1 0] 1900 = .error .unavailable ∧
    (visit (visit (start q 100 [timed 0] 0) 100 (.root shortRoot)) 100 (.finish)).result =
      some (.error .unavailable) ∧
    (via [fromParent 0 0 0 (.topic peerT) .localAuth] (atTop 1 0)).result =
      some (.error .unavailable) := by decide

private def mid : Level :=
  ⟨{host := b, parent := some c}, [], ⟨grant 10, true⟩, none⟩

private def early : Level :=
  ⟨{host := c, parent := none},
    [fromParent 0 0 0 (.topic {t with uri := {t.uri with host := "c"}}) .localAuth],
    ⟨⟨b, c, .topics, some wild, 9, 1991⟩, true⟩, none⟩

/-- The checked resolver rejects the same time reversal as the search machine. -/
theorem reversedPath :
    pathValid q 20 2000 leaf [mid, early] = false ∧
    resolve q 20 [] 1980 [mid, early] = .error .unavailable ∧
    (visit (visit (start q 10 [] 0) 10 (.parent mid)) 20 (.root early)).result =
      some (.error .unavailable) := by decide

private def db : Registry := {site := leaf}

private def central : Registry := {site := top}

private def grantee : Writer := ⟨2, ["a"], false, true⟩

private def writer : Writer := ⟨7, ["a"], true, false⟩

private def added := (replicate true grantee 0 none [.put {t with ttl := 5}] db).2

private def sent := (Link.mk added central writer).transmit 0 (some 2000) 0 t.uri

private def pull := beginSync sent.parent 7 a t.uri

private def pulled := reconcile pull 1000 sent.parent
  (.success pull [{t with ttl := 4}] true 1000)

private def loss := (replicate true grantee 3500 (some 0) [⟨t.uri, none⟩] sent.sender).2

/-- A sender need not know about a parent pull to withdraw its last live row. -/
theorem lostRemoval :
    sent.sender.advertised t.uri = slice writer t.uri sent.parent ∧
    (sent.sender.advertised t.uri).map Row.expires = [some 3000] ∧
    reconciliationResolve {q with pattern := some t.uri} 1000
      (sent.sender.rows.map sent.sender.rowEntry) 1000 = .data [.topic {t with ttl := 4}] ∧
    (slice writer t.uri pulled).map Row.expires = [some 5000] ∧
    (sent.sender.branchWinner 3500 t.uri).isSome = true ∧
    loss.rows = [] ∧ loss.upward = [.remove t.uri] ∧
    (slice writer t.uri pulled).any (current 3500) = true := by decide

private def paired := sent.pull pull 1000 (.success pull [{t with ttl := 4}] true 1000)

private def deleted := paired.step (.write grantee 3500 (some 0) [⟨t.uri, none⟩])

/-- The paired transition retains the longer lease and invalidates stale history. -/
theorem pullBreaksAlignment : paired.Aligned ∧
    (paired.sender.advertised t.uri).map Row.expires = [some 5000] ∧
    paired.sender.sent t.uri = none ∧ deleted.sender.upward = [.remove t.uri] ∧
    (deleted.transmit 3500 (some 0) 3500 t.uri).parent.rows = [] := by
  exact ⟨(pull_preserves_alignment _ _ _ _).1, by decide⟩

private def s1 := beginSync central 7 a wild

private def s2 := beginSync central 7 a t.uri

private def first := reconcile s1 1 central (.success s1 [t] true 1)

private def newer := {t with name := "New"}

/-- Neither replacement nor miss is blocked by an earlier overlapping read. -/
theorem readAsPush : superseded s2 first = false ∧
    (reconcile s2 2 first (.success s2 [newer] true 2)).rows.map Row.info = [newer] ∧
    (reconcile s2 2 first (.failure s2 .notFound true)).rows.map Row.info = [] := by decide

private def svc : Uri := {t.uri with resource := 0}

private def remote := {svc with host := "b"}

private def oldCopy := fromParent 0 0 5 (.service remote)

private def liveCopy := fromParent 1 1 5 (.service remote)

private def hit := fromParent 0 0 0 (.service svc) .localAuth

private def findQ : Query :=
  {q with method := .find, pattern := some {svc with host := "*"}, recursive := false
          policy := fun u => if u == remote then .unavailable else .visible}

/-- An expired duplicate cannot mask unavailable winning-service policy. -/
theorem expiredVeto :
    fresh 5 oldCopy = false ∧ fresh 5 liveCopy = true ∧
    resolve findQ 5 [hit,liveCopy] 1995 = .error .unavailable ∧
    (visit (start findQ 5 [hit,liveCopy,oldCopy]) 5 (.finish)).result =
      some (.error .unavailable) := by decide

private def localCall := invoke findQ 2 0 {svc with host := ""} [1]

private def configured := Rpc.drive (Rpc.beginCall 0 2 0
  {method := ⟨"a", 1, 1, 3, 1⟩, source := {svc with host := ""}, micros := 2000000,
   payload := some [1], localAuthority := "a"}) 0 0 (.submit .ok)

private def canonicalDenial : Rpc.Action :=
  match localCall with
  | .error _ => .poll
  | .ok s =>
    match s.request with
    | none => .poll
    | some r =>
      match Rpc.answer .unsupported r .record (.failure {code := .permissionDenied} false) with
      | none => .poll
      | some resp =>
        let packet : Rpc.ResponseCopy :=
          ⟨1, {resp with sink := svc}, .absent, some 1, some 5⟩
        .response ⟨packet, ⟨r, s.tenure, 5, packet, ⟨true, true, true, true⟩, .unchecked⟩⟩

private def client (authority : String) := invoke findQ 2 0 {svc with host := ""} [1] authority

/-- Configured authority agrees with the upstream slot and does not affect mismatches. -/
theorem contextMissing :
    committed (observe (client "a") 5 canonicalDenial) =
      some (Rpc.Delivery.ofUCode .permissionDenied) ∧
    committed (observe (client "b") 5 canonicalDenial) = none ∧
    committed (observe localCall 5 canonicalDenial) = none ∧
    committed (observe (.ok configured) 5 canonicalDenial) =
      some (Rpc.Delivery.ofUCode .permissionDenied) ∧
    committed (observe (observe localCall 5 canonicalDenial) 2001 .poll) =
      some (Rpc.Delivery.ofUCode .deadlineExceeded) := by decide

private def lost := observe (observe (observe localCall 1 .lose) 2 .clockFailed) 3 .observe

/-- Loss of the handle prevents observation but preserves the decision history. -/
theorem historyOnly :
    (lost.toOption.map (·.forgotten)) = some true ∧
    (lost.toOption.bind (·.observed)) = none ∧
    committed lost = some (Rpc.Delivery.ofUCode .deadlineExceeded) := by decide

/-- The initial send installs the actual narrowed lease. -/
theorem sentAligned : sent.Aligned :=
  transmit_aligned ⟨added,central,writer⟩ (by intro k _; rfl) 0 0 (some 2000) t.uri

/-- The withdrawal reaches even the separately reconciled parent. -/
theorem noRetry :
    (((Link.mk loss pulled writer).transmit 3500 (some 0) 3500 t.uri).parent.rows).any
      (current 3500) = false := by decide

private def miss := [Write.mk t.uri none]

/-- A validated missing deletion falls under general atomic rollback. -/
theorem uncoveredError :
    validateBatch db grantee true miss = none ∧
    (match (replicate true grantee 0 (some 0) miss db).1 with
     | .error .notFound => True
     | _ => False) ∧
    (replicate true grantee 0 (some 0) miss db).2 = db := by
  exact ⟨by decide, by trivial, atomic_failure _ _ _ _ _ .notFound (by rfl)⟩

/-- The parent’s floor is measured from creation rather than reception. -/
theorem delayed_response :
    let response : Level := ⟨top, [atTop 2], ⟨grant 100, true⟩, some (100, 101)⟩
    resolve q 101 [] 1899 [response] = .error .unavailable ∧
    resolve q 101 [] 1899 [{ response with reply := some (101, 100) }] =
      .error .unavailable ∧
    resolve q 101 [] 1899 [{ response with reply := some (101, 101) }] =
      .data [.topic { peerT with ttl := 1 }] := by decide

/-- A new response can carry metadata from an earlier origin. The earlier absolute cap
still bounds emission and the original stale response remains unusable. -/
theorem renewed_source_limit :
    let freshCopy := fromFreshParent 501 501 1499 (.topic { t with ttl := 5 }) 0 0 (some 3000)
    let refresh := fun _ => some (Renewal.upstream ⟨grant 501, true⟩ freshCopy)
    (visit done 501 (.finish refresh)).result =
      some (.data [.topic { t with ttl := 2 }]) := by decide +kernel

/-- A second correlated read is ordered after the first despite identical push revisions. -/
theorem read_order :
    let second := beginSync central 7 a wild 1
    let committed := reconcile second 2 first (.failure second .notFound true)
    committed.reads = [(second, 2), (s1, 1)] ∧ committed.revisions = [] ∧
      committed.rows = [] ∧ (reconcile second 2 first (.failure s1 .notFound true)).rows =
        first.rows := by decide

/-- A live metadata conflict blocks the entire response, including other visible data. -/
theorem live_conflict :
    resolve { findQ with policy := fun _ => .visible } 4 [hit, liveCopy, oldCopy] 1996 =
      .error .unavailable := by decide

private def base : Link := ⟨db, central, writer⟩

private def permanent := (base.step (.write grantee 0 none [.put t])).step
  (.send 0 (some 0) 0 t.uri)

private def erased := permanent.step (.write grantee 1 (some 0) miss)

private def short := { t with ttl := 1, name := "B" }

private def fleeting := erased.step (.write grantee 2 none [.put short])

private def blocked := fleeting.step (.send 3 (some 0) 3 t.uri)

private def retried := blocked.step (.send 1002 (some 0) 1002 t.uri)

/-- The old permanent row is withdrawn even though a suppressed replacement took its
queue position. A later retry leaves the now-empty slice alone. -/
theorem withdrawal_recovered :
    erased.sender.upward = [.remove t.uri] ∧
    blocked.sender.upward = [.put (install grantee 2 none short)] ∧
    blocked.sender.withdrawals = [t.uri] ∧ blocked.parent.rows.map Row.info = [t] ∧
    blocked.sender.branchWinner 1002 t.uri = none ∧
    retried.sender.withdrawals = [] ∧ retried.sender.upward = [] ∧
    retried.parent.rows = [] ∧
    (retried.transmit 90000 (some 0) 90000 t.uri).parent.rows = [] := by decide +kernel

private def refused := ({ fleeting with writer := { writer with authorities := [] } } :
  Link).transmit 2 (some 0) 2 t.uri

private def accepted := fleeting.transmit 2 (some 0) 2 t.uri

private def request := beginSync blocked.parent 7 a t.uri

private def retained := blocked.pull request 4 (.success request [t] true 4)

private def absent := blocked.pull request 4 (.failure request .notFound true)

#guard refused.sender.withdrawals == [t.uri] && refused.parent.rows == permanent.parent.rows

#guard ({ refused with writer } : Link).transmit 1002 (some 0) 1002 t.uri |>.parent.rows.isEmpty

#guard accepted.sender.withdrawals.isEmpty && accepted.parent.rows.map Row.info == [short]

#guard (accepted.sender.reset 1002).upward.isEmpty && (sent.sender.reset 5000).withdrawals.isEmpty

#guard retained.sender.withdrawals == [t.uri] &&
  (retained.transmit 1002 (some 0) 1002 t.uri).parent.rows.isEmpty

#guard absent.sender.withdrawals.isEmpty && absent.parent.rows.isEmpty &&
  (absent.transmit 1002 (some 0) 1002 t.uri).sender.upward.isEmpty

private def finishAt (rows : List Entry) (r : Level) (n : Nat) :=
  (visit (visit (start q 0 rows) n (.root r)) n .finish).result

private def arrival (rows : List Entry) (n : Nat) : Level :=
  { root rows with reply := some (0, n) }

/-- Empty replies have no entry-residence test. A nonempty reply can also arrive on time
after every residence cap has elapsed, yielding a completed miss if there is no local hit. -/
theorem deadline_equality :
    finishAt [timed 0] (arrival [] 2000) 2000 = some (.data [.topic t]) ∧
    finishAt [] (arrival [atTop 0] 2000) 2000 = some (.error .notFound) ∧
    finishAt [timed 0] (arrival [] 2001) 2001 = some (.error .deadlineExceeded) ∧
    let d : Dispatch := ⟨a, b, .topics, some wild, 0, 1⟩
    let r : Level := ⟨top, [], ⟨d, true⟩, some (0, 1)⟩
    resolve { q with ttl := 1 } 1 [timed 0] 0 [r] = .data [.topic t] := by decide +kernel

/-- A one-second descriptor expires exactly at receipt. Other winners still reach the child,
while failed encoding before departure continues to fail the whole branch. -/
theorem expiry_in_transit :
    finishAt [timed 0] (arrival [atTop 1] 999) 1000 = some (.data [.topic t]) ∧
    finishAt [timed 0] (arrival [atTop 1] 1000) 1000 = some (.data [.topic t]) ∧
    finishAt [] (arrival [atTop 1] 1000) 1000 = some (.error .notFound) ∧
    finishAt [] (arrival [atTop 1, timed 0] 1000) 1000 = some (.data [.topic t]) ∧
    finishAt [timed 0] { root [atTop 1] with reply := some (100, 1000) } 1000 =
      some (.error .unavailable) := by decide +kernel

private def earlyRead := beginSync central 7 a t.uri 10

private def afterPush := (replicate true writer 1 none [.put t] central).2

private def inFlight := beginSync afterPush 7 a t.uri 11

private def aborted := resync true earlyRead 3 afterPush (.failure earlyRead .notFound true)

private def completed := reconcile inFlight 4 aborted (.success inFlight [t] true 2)

private def nextRead := beginSync completed 7 a t.uri 12

private def action := resync false nextRead 5 completed (.success nextRead [newer] true 5)

/-- The pre-abort read can update the cache. Only the subsequent round spends the retry. -/
theorem retry_barrier :
    aborted.next 7 = 1003 ∧ completed.reads = [(inFlight, 4)] ∧
    completed.refetch = [(7, t.uri)] ∧ completed.rows.map Row.info = [t] ∧
    inFlight.generation < nextRead.generation ∧
    action.reads = [(nextRead, 5), (inFlight, 4)] ∧ action.rows.map Row.info = [newer] ∧
    action.refetch = [] := by decide +kernel

#guard (reconcile inFlight 4 aborted (.failure inFlight .notFound true)).refetch == [(7, t.uri)]

#guard let again := reconcile earlyRead 5 completed (.success earlyRead [t] true 2)
       let old := reconcile nextRead 6 again (.failure nextRead .notFound true)
       let freshRead := beginSync old 7 a t.uri 13
       old.refetch == [(7, t.uri)] && freshRead.generation == 2 &&
         (resync false freshRead 7 old (.failure freshRead .notFound true)).refetch.isEmpty

/-- Bare and qualified aliases invalidate the very same pending put. -/
theorem coalesced_aliases :
    let bare := { t.uri with host := "" }
    let s := (replicate true grantee 1 none [.put newer] permanent.sender).2
    s.upward = [.put (install grantee 1 none newer)] ∧
    (s.commit 2 [] [bare] []).upward = [.remove t.uri] ∧
    (s.commit 2 [] [t.uri, bare, bare, t.uri] []).upward = [.remove t.uri] ∧
    (s.commit 2 [] [bare, t.uri] []).withdrawals = [t.uri] := by decide +kernel

end Audit

namespace Boundaries

private def a : Host := ⟨"a", by decide⟩

private def b : Host := ⟨"b", by decide⟩

private def leaf : Site := {host := a, parent := some b}

private def top : Site := {host := b, parent := none}

private def t : Topic := ⟨⟨"a", 1, 1, 1, 32768⟩, 32768, "old", "X", [], some 1, 0⟩

private def bare := { t.uri with host := "" }

private def v := { t with name := "new", ttl := 1 }

private def wild := { t.uri with host := "*", resource := 65535 }

private def query : Query :=
  { site := leaf, policy := fun _ => .visible, method := .topics, pattern := some wild,
    recursive := true, permitted := true, level := 1, ttl := 2000 }

private def entry (x : Topic) := fromParent 0 0 0 (.topic x) .localAuth

private def origin : Registry := {site := leaf}

private def emptyParent : Registry := {site := top}

private def owner : Writer := ⟨2, ["a"], false, true⟩

private def sender : Writer := ⟨7, ["a"], true, false⟩

private def base : Link := ⟨origin, emptyParent, sender⟩

private def put := base.step (.write owner 0 none [.put t])

private def confirmed := put.step (.send 0 (some 0) 0 bare)

private def lost := confirmed.step (.write owner 2 (some 0) [⟨bare, none⟩])

private def added := lost.step (.write owner 4 none [.put {v with uri := bare}])

private def held := added.step (.send 5 (some 0) 5 bare)

-- Both requests begin after the acknowledged push. The first answer is created at 1.
-- At 2 explicit deletion is visible at the sender. The second answer is a miss at 3.
private def beforeDelete := beginSync confirmed.parent 7 a t.uri 70

private def afterDelete := beginSync lost.parent 7 a t.uri 71

private def missAtSix : Link.Event := .pull afterDelete 6 (.failure afterDelete .notFound true)

private def oldAtSeven : Link.Event := .pull beforeDelete 7 (.success beforeDelete [t] true 1)

private def cleared := held.step missAtSix

private def restored := cleared.step oldAtSeven

private def drained := restored.step (.send 1004 (some 0) 1004 bare)

private def late := drained.step (.send 90000 (some 0) 90000 t.uri)

private def result (l : Link) (now : Nat) := resolve {query with site := top} now
  (l.parent.rows.map l.parent.rowEntry) 2000

private def senderRead (l : Link) (n : Nat) :=
  reconciliationResolve {query with pattern := some t.uri} n
    (l.sender.rows.map l.sender.rowEntry) 2000

/-- The later miss retires active work. An older live answer restores it until delivery. -/
theorem reorderedPulls :
    senderRead confirmed 1 = .data [.topic t] ∧ senderRead lost 3 = .error .notFound ∧
    beforeDelete.requestId ≠ afterDelete.requestId ∧
    superseded afterDelete held.parent = false ∧ held.sender.withdrawals = [t.uri] ∧
    cleared.parent.rows = [] ∧ cleared.sender.withdrawals = [] ∧
    superseded beforeDelete cleared.parent = false ∧
    restored.parent.reads = [(beforeDelete, 7), (afterDelete, 6)] ∧
    (restored.sender.advertised t.uri).map Row.info = [t] ∧
    restored.sender.withdrawals = [t.uri] ∧ restored.sender.upward.map Delta.key = [t.uri] ∧
    drained.sender.upward = [] ∧ drained.sender.withdrawals = [] ∧
    cleared.sender.lossAt t.uri = some 2 ∧ restored.sender.lossAt t.uri = some 2 ∧
    restored.parent.revisions = confirmed.parent.revisions ∧
    drained.sender.lossAt t.uri = none ∧ drained.parent.rows = [] ∧
    senderRead late 90000 = .error .notFound ∧ result late 90000 = .error .notFound := by
  decide +kernel

/-- The corrected trace retains alignment over every paired transition. -/
theorem stillAligned : late.Aligned :=
  interleaved_alignment base (by intro k _; rfl)
    [.write owner 0 none [.put t], .send 0 (some 0) 0 bare,
      .write owner 2 (some 0) [⟨bare, none⟩], .write owner 4 none [.put {v with uri := bare}],
      .send 5 (some 0) 5 bare, missAtSix, oldAtSeven,
      .send 1004 (some 0) 1004 bare, .send 90000 (some 0) 90000 t.uri]

-- Same authenticated snapshots, without any replacement, with an intervening empty-slice send.
private def noReplacement := (lost.step missAtSix).transmit 6 (some 0) 6 bare

private def resurrected := noReplacement.step oldAtSeven

/-- Without a replacement, even an intervening send on the empty slice is harmless. -/
theorem staleAfterDrain :
    noReplacement.sender.upward = [] ∧ noReplacement.sender.withdrawals = [] ∧
    noReplacement.parent.rows = [] ∧ resurrected.sender.rows = [] ∧
    (resurrected.sender.advertised t.uri).map Row.info = [t] ∧
    resurrected.sender.withdrawals = [t.uri] ∧
    (resurrected.transmit 8 (some 0) 8 bare).parent.rows = [] ∧
    result (resurrected.transmit 8 (some 0) 8 bare) 90000 = .error .notFound ∧
    result ((lost.step missAtSix).step oldAtSeven |>.transmit 8 (some 0) 8 bare) 90000 =
      .error .notFound := by decide +kernel

/-- No false recovery on a later snapshot, ordinary expiry, or a superseding push. -/
theorem replacement_and_expiry :
    let newRead := beginSync added.parent 7 a t.uri 72
    let newer := cleared.pull newRead 7 (.success newRead [v] true 4)
    let expired := newer.transmit 1004 none 1004 bare
    let accepted := added.transmit 4 (some 0) 4 bare
    senderRead added 4 = .data [.topic v] ∧
    newer.sender.withdrawals = [] ∧ newer.sender.lossAt t.uri = some 2 ∧
    (newer.step oldAtSeven).sender.withdrawals = [t.uri] ∧
    expired.sender.withdrawals = [] ∧ expired.sender.upward = [] ∧
    expired.parent.revisions = confirmed.parent.revisions ∧
    accepted.sender.lossAt t.uri = none ∧ (accepted.sender.reset 1004).lossAt t.uri = none ∧
    (accepted.step oldAtSeven).sender.withdrawals = [] ∧
    (accepted.step oldAtSeven).parent.rows.map Row.info = [v] := by decide +kernel

/-- A first in-flight read can also outlive a deletion, even within the same tick.
No withdrawal is active until the delayed answer installs the old topic. -/
theorem before_first_push :
    let first := beginSync put.parent 7 a t.uri 73
    let deleted := put.step (.write owner 2 (some 0) [⟨bare, none⟩])
    let paired := deleted.pull first 3 (.success first [t] true 2)
    senderRead put 2 = .data [.topic t] ∧ deleted.sender.upward = [] ∧
    deleted.sender.withdrawals = [] ∧ deleted.sender.lossAt t.uri = some 2 ∧
    paired.sender.withdrawals = [t.uri] ∧ paired.parent.revisions = [] ∧
    (paired.transmit 4 none 4 bare).parent.rows = [] := by decide +kernel

private def md : Dispatch := ⟨a, b, .topics, some wild, 0, 2000⟩

-- A child that observes the outbound call after its capped deadline.
private def cap : Nat := 0xffffffff

private def offsetQ := {query with ttl := 0xffffffff}

private def offset := start offsetQ 0 [entry t] 2

private def capped := {md with granted := cap}

private def cappedRoot : Level := ⟨top, [], ⟨capped, true⟩, none⟩

private def afterCap := visitTimed offset (some (cap + 1)) .finish

/-- Either creation lead shortens the parent budget. A late wait closes immediately. -/
theorem missedParentTimeout :
    offset.deadline = cap + 2 ∧ offset.dispatchedBudget = some capped ∧
    (visitTimed offset (some cap) .finish).result = none ∧
    (visit (visit offset cap (.root cappedRoot)) cap .finish).result =
      some (.data [.topic t]) ∧
    capped.created + capped.granted < afterCap.now ∧ afterCap.now < afterCap.deadline ∧
    afterCap.result = some (.error .deadlineExceeded) ∧ outbound afterCap = none ∧
    afterCap.dispatchedBudget = none ∧ outbound {offset with now := cap + 1} = none ∧
    (visit offset (cap + 1) (.failure false)).result = some (.error .deadlineExceeded) ∧
    (visit offset (cap + 1) (.root cappedRoot)).result = some (.error .deadlineExceeded) ∧
    (visit offset (cap + 1) (.failure true)).result = some (.error .deadlineExceeded) ∧
    (visitTimed (start offsetQ 0 [entry t] 1) (some (cap + 1)) .finish).result =
      some (.error .deadlineExceeded) ∧
    (visitTimed offset (some (cap + 3)) .finish).result = some (.error .deadlineExceeded) := by
  decide +kernel

/-- A consumed grant no longer limits the admitted call. Equality permits the reply
and a non-timeout failure, while the next pending observation must expire. -/
theorem capped_boundary :
    let one := start offsetQ 0 [entry t] 1
    let completed := visit offset cap (.root cappedRoot)
    (visit one cap .finish).result = none ∧
    (visit one cap (.failure false)).result = some (.error .unavailable) ∧
    (visit one (cap + 1) (.failure false)).result = some (.error .deadlineExceeded) ∧
    (visit one (cap + 1) .finish).dispatchedBudget = none ∧
    outbound (visit one (cap + 1) .finish) = none ∧
    (visit (visit one cap (.root cappedRoot)) cap .finish).result = some (.data [.topic t]) ∧
    (visit offset cap (.failure false)).result = some (.error .unavailable) ∧
    (visit completed (cap + 1) .finish).result = some (.data [.topic t]) ∧
    (visit afterCap cap (.root cappedRoot)).result = some (.error .deadlineExceeded) := by
  decide +kernel

private def svc := { t.uri with resource := 0 }

private def remote := {svc with host := "b"}

private def service (key : Uri) := fromParent 0 0 0 (.service key) .localAuth

private def find (p : Visibility) :=
  {query with method := .find, policy := fun k => if k == remote then p else .visible}

private def atEnd (p : Visibility) (n : Nat) :=
  let d := {md with method := Method.find}
  let r : Level := ⟨top, [service remote], ⟨d, true⟩, some (1, n)⟩
  visit (start (find p) 0 [service svc]) n (.root r)

private def finishAt (p : Visibility) (n : Nat) := (visit (atEnd p n) n .finish).result

/-- At equality both winners reach stage 4. A missing policy blocks the entire reply. -/
theorem policyAtD :
    (atEnd .unavailable 2000).result = none ∧ (atEnd .unavailable 2000).complete = true ∧
    pathValid (find .unavailable) 2000 2000 leaf (atEnd .unavailable 2000).path = true ∧
    (select (find .unavailable) 2000 [service svc] (atEnd .unavailable 2000).path).map
      Entry.key = [svc, remote] ∧
    finishAt .visible 2000 = some (.data [.service svc, .service remote]) ∧
    finishAt .restricted 2000 = some (.data [.service svc]) ∧
    finishAt .unavailable 1999 = some (.error .unavailable) ∧
    finishAt .unavailable 2000 = some (.error .unavailable) ∧
    finishAt .unavailable 2001 = some (.error .deadlineExceeded) := by decide +kernel

/-- Local policy failure observes the same inclusive deadline and clock failure rule. -/
theorem localPolicyAtD :
    let k := {find .unavailable with recursive := false}
    let s := start k 0 [service remote]
    (visitTimed s (some 2000) .finish).result = some (.error .unavailable) ∧
    (visitTimed s (some 2001) .finish).result = some (.error .deadlineExceeded) ∧
    (visitTimed s (some 1999) .finish).result = some (.error .unavailable) ∧
    (visitTimed s none .finish).result = some (.error .deadlineExceeded) ∧
    (visitTimed (start (find .unavailable) 0 []) (some 2000) (.failure false)).result =
      some (.error .unavailable) ∧
    (visitTimed (start (find .unavailable) 0 []) (some 2000) .finish).result = none := by
  decide +kernel

-- A push of the survivor is redundant at deletion time. The parent has not yet installed
-- the higher-priority grantee's answer. These reads are independent of the push log.
private def higher : Writer := { owner with id := 1 }

private def oldAnswer := { t with name := "deleted" }

private def initial (x : Topic) :=
  (base.step (.write owner 0 none [.put x])).step (.send 0 (some 0) 0 bare)

private def dominant (x : Topic) := (initial x).step (.write higher 1 none [.put oldAnswer])

private def snapshot (x : Topic) := beginSync (dominant x).parent 7 a t.uri 80

private def removeHigh : Link.Event := .write higher 3 (some 0) [⟨bare, none⟩]

private def fallback (x : Topic) := (dominant x).step removeHigh

private def response (x : Topic) (n : Nat) : Link.Event :=
  .pull (snapshot x) n (.success (snapshot x) [oldAnswer] true 2)

private def delayed (x : Topic) := (fallback x).step (response x 4)

private def delivered (x : Topic) := (delayed x).step (.send 5 (some 0) 5 bare)

/-- The delayed response really commits. The next push alone restores the survivor. -/
theorem delayed_survivor :
    senderRead (dominant t) 2 = .data [.topic oldAnswer] ∧
    senderRead (fallback t) 3 = .data [.topic t] ∧ (fallback t).sender.upward = [] ∧
    (fallback t).sender.lossAt t.uri = none ∧ (delayed t).parent.reads = [(snapshot t, 4)] ∧
    (delayed t).parent.revisions = confirmed.parent.revisions ∧
    result (delayed t) 4 = .data [.topic oldAnswer] ∧ (delayed t).sender.sent t.uri = none ∧
    (delayed t).sender.upward = [.put (install owner 0 none t)] ∧
    (delayed t).sender.withdrawals = [] ∧ (delivered t).sender.upward = [] ∧
    (delivered t).sender.sent t.uri = some (install owner 0 none t) ∧
    (delivered t).parent.revisions = (7, t.uri) :: confirmed.parent.revisions ∧
    superseded (snapshot t) (delivered t).parent = true ∧
    result (delivered t) 5 = .data [.topic t] ∧
    result ((delivered t).step (.send 90000 none 90000 t.uri)) 90000 = .data [.topic t] := by
  decide +kernel

private def restricted := { t with permission := some 0 }

private def wide (l : Link) (now : Nat) :=
  reconciliationResolve { query with level := 0 } now (l.sender.rows.map l.sender.rowEntry) 2000

/-- The low-permission version can no longer leak through the parent after delivery. -/
theorem delayed_restricted :
    wide (dominant restricted) 2 = .data [.topic oldAnswer] ∧
    wide (fallback restricted) 3 = .data [.topic restricted] ∧
    result (initial restricted) 0 = .error .permissionDenied ∧
    (delayed restricted).sender.upward = [.put (install owner 0 none restricted)] ∧
    (delivered restricted).parent.rows.map Row.info = [restricted] ∧
    result (delivered restricted) 5 = .error .permissionDenied ∧
    result (delivered restricted) 90000 = .error .permissionDenied := by decide +kernel

private def interim := confirmed.step (.write owner 0 (some 0) [⟨bare, none⟩])

private def missing := beginSync interim.parent 7 a t.uri 81

private def again := interim.step (.write owner 0 none [.put t])

private def flush : Link.Event := .pull missing 1 (.failure missing .notFound true)

private def flushed := again.step flush

private def resent := flushed.step (.send 2 (some 0) 2 t.uri)

/-- Identical source versions in one millisecond cannot hide a destructive miss. -/
theorem same_tick_reinsert :
    senderRead interim 0 = .error .notFound ∧ again.sender.upward = [] ∧
    again.sender.withdrawals = [t.uri] ∧ flushed.sender.withdrawals = [] ∧
    flushed.parent.rows = [] ∧ flushed.parent.revisions = confirmed.parent.revisions ∧
    flushed.sender.upward = [.put (install owner 0 none t)] ∧
    resent.sender.upward = [] ∧ result resent 2 = .data [.topic t] ∧
    resent.parent.revisions = (7, t.uri) :: confirmed.parent.revisions := by decide +kernel

/-- A short survivor cannot be exported. The deleted permanent answer can arrive on
either side of expiry. A successful withdrawal is still needed in both orders. -/
theorem delayed_short_survivor :
    let short := { t with ttl := 1 }
    let early := (delivered short).transmit 1000 none 1000 bare
    let lateRead := (fallback short).step (response short 1000)
    let after := lateRead.transmit 1001 none 1001 t.uri
    let natural := (initial short).sender.reset 1000
    (fallback short).sender.retiredAt t.uri = some 3 ∧
    (delivered short).sender.upward = [.put (install owner 0 none short)] ∧
    (delivered short).sender.withdrawals = [t.uri] ∧
    (delivered short).parent.rows.map Row.info = [oldAnswer] ∧
    early.parent.rows = [] ∧ early.sender.retiredAt t.uri = none ∧
    lateRead.sender.withdrawals = [t.uri] ∧ after.parent.rows = [] ∧
    natural.retiredAt t.uri = none ∧ natural.withdrawals = [] ∧ natural.upward = [] := by
  decide +kernel

/-- Repeated reads preserve one queued put. Failed authentication cannot consume it.
Re-evaluation at send time skips the expired higher-priority version. -/
theorem delayed_revalidation :
    let transient := { oldAnswer with ttl := 1 }
    let queued := (delayed t).step (.write higher 5 none [.put transient])
    let twice := queued.step (response t 6)
    let denied := ({ twice with writer := { sender with authorities := [] } } :
      Link).transmit 1005 (some 0) 1005 bare
    twice.sender.upward = [.put (install higher 5 none transient)] ∧
    denied.sender.upward = twice.sender.upward ∧ denied.parent.rows = twice.parent.rows ∧
    result (twice.transmit 1005 (some 0) 1005 bare) 1005 = .data [.topic t] := by
  decide +kernel

/-- One wildcard result both omits a confirmed key and introduces a second key with a
pending version. Coalescing leaves exactly the two current winners. Each send is local. -/
theorem mixed_pull :
    let u := { t with uri := { t.uri with resource := 32769 }, id := 32769 }
    let token := beginSync confirmed.parent 7 a wild 82
    let source := confirmed.step (.write owner 3 none [.put u])
    let reply := Refresh.success token [{ u with name := "prior" }] true 2
    let out := source.pull token 4 reply
    let second := out.transmit 5 none 5 u.uri
    let done := second.transmit 6 none 6 bare
    out.parent.revisions = confirmed.parent.revisions ∧
    out.sender.upward = [.put (install owner 0 none t), .put (install owner 3 none u)] ∧
    second.sender.upward.map Delta.key = [t.uri] ∧ second.parent.rows.map Row.info = [u] ∧
    done.sender.upward = [] ∧ done.parent.rows.map Row.info = [t, u] ∧
    (done.pull token 7 reply).sender.upward = [] ∧
    (done.pull token 7 reply).parent.rows = done.parent.rows := by decide +kernel

private def temporary := { t with name := "temporary", ttl := 3 }

private def lower : Writer := { owner with id := 3 }

private def alongside (x : Topic) := (initial temporary).step (.write lower 10 none [.put x])

private def due : Link.Event := .send 3000 (some 0) 3000 bare

/-- A lower grantee stays silent until the exact source boundary. The send through a
local alias changes one qualified key, supersedes older reads and never repeats the put. -/
theorem expiry_successor :
    let both := alongside t
    let token := beginSync both.parent 7 a t.uri 83
    let out := both.step due
    both.sender.upward = [] ∧ both.sender.withdrawals = [] ∧
    both.sender.branchWinner 2999 t.uri = some (install owner 0 none temporary) ∧
    (both.transmit 2999 (some 0) 2999 bare).parent.revisions = [(7, t.uri)] ∧
    out.sender.sent t.uri = some (install lower 10 none t) ∧
    out.parent.revisions = [(7, t.uri), (7, t.uri)] ∧ superseded token out.parent ∧
    result out 3000 = .data [.topic t] ∧ result out 91000 = .data [.topic t] ∧
    (out.transmit 91000 none 91000 t.uri).parent.revisions = out.parent.revisions ∧
    ((initial temporary).step due).parent.revisions = [(7, t.uri)] := by decide +kernel

/-- An earlier successful repair clears its queue but preserves the next source deadline. -/
theorem expiry_after_repair :
    let high := (alongside t).step (.write higher 20 none [.put oldAnswer])
    let token := beginSync high.parent 7 a t.uri 84
    let gone := high.step (.write higher 40 (some 0) [⟨bare, none⟩])
    let waiting := gone.pull token 50 (.success token [oldAnswer] true 30)
    let fixed := waiting.transmit 1000 (some 0) 1000 t.uri
    waiting.sender.upward = [.put (install owner 0 none temporary)] ∧
    result fixed 1000 = .data [.topic { temporary with ttl := 2 }] ∧
    fixed.sender.upward = [] ∧ fixed.sender.withdrawals = [] ∧
    result (fixed.step due) 3000 = .data [.topic t] ∧
    result (waiting.step due) 3000 = .data [.topic t] := by decide +kernel

/-- A reconciled child can succeed a domain grantee. Preserve the remote authority. -/
theorem expiry_after_child_read :
    let domain : Site := { host := ⟨"domain", by decide⟩, parent := some b }
    let middle : Link := ⟨{site := domain}, emptyParent, sender⟩
    let sent := (middle.step (.write owner 0 none [.put temporary])).step
      (.send 0 (some 0) 0 t.uri)
    let token := beginSync sent.sender 31 a t.uri 85
    let learned := sent.step (.read token 10 (.success token [t] true 8))
    let out := learned.transmit 3000 (some 0) 3000 t.uri
    learned.sender.upward = [] ∧ learned.sender.withdrawals = [] ∧
    out.sender.sent t.uri = some ⟨31, t, 8, none, .childReplicated⟩ ∧
    result out 3000 = .data [.topic t] ∧ out.parent.revisions = [(7, t.uri), (7, t.uri)] := by
  decide +kernel

/-- Suppressed and denied finite puts remain eligible. A successful retry debits the
delay and narrows the wire lease. Its earlier expiry alone cannot retrigger a push. -/
theorem expiry_finite_retry :
    let both := alongside { t with ttl := 6 }
    let refused := ({ both with writer := { sender with authorities := [] } } : Link).step due
    let unbounded := ({ refused with writer := sender } : Link).transmit 3000 none 3000 bare
    let late := unbounded.transmit 3000 (some 9) 3010 bare
    let ok := late.transmit 3100 (some 200) 3200 bare
    refused.parent.revisions = [(7, t.uri)] ∧ unbounded.parent.revisions = [(7, t.uri)] ∧
    late.parent.revisions = [(7, t.uri)] ∧ late.sender.sent t.uri = some
      (install owner 0 none temporary) ∧ ok.parent.revisions = [(7, t.uri), (7, t.uri)] ∧
    result ok 3200 = .data [.topic { t with ttl := 2 }] ∧
    (slice sender t.uri ok.parent).map Row.expires = [some 5200] ∧
    (ok.transmit 5200 (some 0) 5200 bare).parent.revisions = ok.parent.revisions ∧
    (ok.transmit 6010 (some 0) 6010 bare).parent.revisions = ok.parent.revisions := by
  decide +kernel

/-- An outer cap on an otherwise unlimited winner controls the first handoff. Before the narrowed
parent wire lease expires (`t = 999`), transmit is inert; at `t = 1000` when the parent wire lease
expires while `owner` still has 2s remaining, transmit refreshes `owner` on the parent
until `t = 3000`; then `lower` and a third writer take over at `3000` and `5010`. -/
theorem consecutive_expiries :
    let limited := base.step (.write owner 0 (some 3) [.put t])
    let first := limited.step (.send 0 (some 2000) 0 bare)
    let next := first.step (.write lower 10 none [.put { v with ttl := 5 }])
    let all := next.step (.write { lower with id := 4 } 20 none [.put oldAnswer])
    let before := all.transmit 999 (some 0) 999 t.uri
    let refreshed := before.transmit 1000 (some 0) 1000 t.uri
    let second := refreshed.step due
    let third := second.transmit 5010 none 5010 bare
    (slice sender t.uri first.parent).map Row.expires = [some 1000] ∧
    before.parent.revisions = [(7, t.uri)] ∧
    result refreshed 1000 = .data [.topic { t with ttl := 2 }] ∧
    (slice sender t.uri refreshed.parent).map Row.expires = [some 3000] ∧
    second.sender.upward = [] ∧
    result second 3000 = .data [.topic { v with ttl := 2 }] ∧
    result third 5010 = .data [.topic oldAnswer] ∧
    third.parent.revisions = [(7, t.uri), (7, t.uri), (7, t.uri), (7, t.uri)] := by decide +kernel

end Boundaries

-- Expired advertised-lease refresh & `.remove` + `.notFound` convergence regression guards:
#guard
  let hP : Host := ⟨"p", by decide⟩
  let hC : Host := ⟨"c", by decide⟩
  let k1 : Uri := ⟨"c", 1, 1, 1, 0x8001⟩
  let t5 : Topic := ⟨k1, 0x8001, "t", "M", [], none, 5⟩
  let wG : Writer := ⟨1, ["c"], false, true⟩
  let wC : Writer := ⟨2, ["c"], true, false⟩
  let l0 : Link := ⟨{ site := { host := hC, parent := some hP } },
                    { site := { host := hP, parent := none } }, wC⟩
  let l1 := l0.step (.write wG 0 none [.put t5])
  let l2 := l1.step (.send 0 (some 4000) 0 k1)   -- parent expires at 1000, sender at 5000
  let l3 := l2.step (.send 4000 (some 0) 4000 k1) -- refreshes remaining 1s at parent
  let l4 := l2.step (.write wG 4000 (some 0) [⟨k1, none⟩])
  let l5 := l4.step (.send 4000 (some 0) 4000 k1) -- .remove + .notFound converges
  !(slice wC k1 l2.parent).any (current 4000) &&
    (slice wC k1 l3.parent).any (current 4000) &&
    l5.sender.upward.isEmpty && l5.sender.withdrawals.isEmpty && (l5.sender.sent k1).isNone

end Discovery

end Execution

end UPProtocol
