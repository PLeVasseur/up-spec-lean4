import UPProtocol.Prelude

/-!
# Stock SOME/IP service translation

Identifier tables, inbound REQUEST order, and conditional correlation across key reuse.

* up-l1/bindings/someip/stock-profile-and-identifiers.adoc
  dsn~up-transport-someip-identifiers~1, dsn~up-transport-someip-id-table-forward-mapping~1
  dsn~up-transport-someip-id-table-inverse-mapping~1, dsn~up-transport-someip-special-service-id-0101-not-refused~1
  dsn~up-transport-someip-special-service-id-433f-not-refused~1, dsn~up-transport-someip-id-no-masking~1
  dsn~up-transport-someip-id-no-offset~1, dsn~up-transport-someip-id-table-duplicate-refused~1
  dsn~up-transport-someip-id-table-method-range-refused~1, dsn~up-transport-someip-id-table-event-range-refused~1
  dsn~up-transport-someip-id-table-reserved-refused~1, dsn~up-transport-someip-id-table-direct-collision-refused~1
  dsn~up-transport-someip-id-table-dual-use-refused~1
* up-l1/bindings/someip/message-type-and-status.adoc
  dsn~up-transport-someip-sink-source-mapping~1, dsn~up-transport-someip-sink-source-mapping-service-id~1
  dsn~up-transport-someip-sink-source-mapping-method-event-id~1, dsn~up-transport-someip-sink-source-mapping-interface-version~1
* up-l1/bindings/someip/inbound-admission.adoc
  dsn~up-transport-someip-request-list~1, dsn~up-transport-someip-request-list-stop-first~1
  dsn~up-transport-someip-request-step1-returncode~1, dsn~up-transport-someip-request-step2-session-zero~1
  dsn~up-transport-someip-request-step3-method-range~1, dsn~up-transport-someip-request-step4-undeclared-service~1
  dsn~up-transport-someip-request-step5-wrong-version~1, dsn~up-transport-someip-request-step6-unknown-method~1
  dsn~up-transport-someip-request-step7-order~1, dsn~up-transport-someip-request-step7-pre-reconstruction~1
  dsn~up-transport-someip-request-step7-no-identity-no-reply~1, dsn~up-transport-someip-request-step7-body-not-admitted-no-reply~1
  dsn~up-transport-someip-generated-reply-form~1, dsn~up-transport-someip-generated-reply-return-code~1
* up-l1/bindings/someip/uuids.adoc
  dsn~up-transport-someip-received-key-repeat-refused~1, dsn~up-transport-someip-received-key-repeat-nothing-sent~1
  dsn~up-transport-someip-request-correlation~1, dsn~up-transport-someip-association-scope-per-connection~1
  dsn~up-transport-someip-session-candidate-order~1, dsn~up-transport-someip-next-candidate-initial~1
  dsn~up-transport-someip-next-candidate-subsequent~1, dsn~up-transport-someip-strict-next-candidate~1
  dsn~up-transport-someip-strict-next-refused~1, dsn~up-transport-someip-live-uniqueness~1
  dsn~up-transport-someip-exclusion-after-release~1, dsn~up-transport-someip-reuse-boundary-association~1
  dsn~up-transport-someip-reuse-boundary-bound-d~1, dsn~up-transport-someip-reuse-boundary-cycle~1
  dsn~up-transport-someip-cycle-residual~1, dsn~up-transport-someip-candidate-no-second-request~1
* up-l1/bindings/someip/reverse-entry-lifecycle.adoc
  dsn~up-transport-someip-full-cache-stock-request-refused~1, dsn~up-transport-someip-full-cache-stock-request-no-send~1
  dsn~up-transport-someip-forward-entry-key~1
* up-l1/bindings/someip/entry-lifecycle-rules.adoc
  dsn~up-transport-someip-entry-lifecycles~1
-/

namespace UPProtocol.Transport.SomeIp

/-- A table is scoped to one field of one service. -/
inductive Field where
  | service | instance | major | method | event
  deriving DecidableEq

/-- Ordinary service identifiers, excluding the stock profile's reserved values. -/
def eligible : Field → Nat → Bool
  | .service, n => decide (1 ≤ n ∧ n ≤ 0xFFFD)
  | .instance, n => decide (1 ≤ n ∧ n ≤ 0xFFFE)
  | .major, n => decide (n ≤ 0xFE)
  | .method, n => decide (1 ≤ n ∧ n ≤ 0x7FFE)
  | .event, n => decide (0x8001 ≤ n ∧ n ≤ 0xFFFE)

/-- The two ordinary resource ranges are disjoint. -/
theorem methodNotEvent (id : Nat) (ok : eligible .method id) : ¬ eligible .event id := by
  simp [eligible] at *
  omega

/-- Check the entire deployed mapping, including direct uses as identity pairs.
    Source values have already passed UUri validation. -/
def validTable (field : Field) (direct : List Nat) (exceptions : List (Nat × Nat)) : Bool :=
  let rows := exceptions ++ direct.map (fun n => (n, n))
  decide ((rows.map Prod.fst).Nodup ∧ (rows.map Prod.snd).Nodup) &&
    rows.all (fun row => eligible field row.2)

/-- The direct map never masks an unrepresentable value. -/
def directImage (field : Field) (n : Nat) : Option Nat :=
  if eligible field n then some n else none

/-- Event and RPC identities use different sides of the UMessage. -/
structure Address where
  service : Nat
  instanceId : Nat
  major : Nat
  resource : Nat
  deriving DecidableEq

/-- A wire Message ID contains just Service ID and Method or Event ID. -/
structure MessageId where
  service : Nat
  resource : Nat
  deriving DecidableEq

/-- The default service-side mapping, after address and recipient checks.
    Instance remains discovery context. Method responses use the service source. -/
def direct (kind : UMessageType) (source sink : Address) : Option (MessageId × Nat) := do
  let a := if kind = .request then sink else source
  let f ← match kind with
    | .publish | .notification => some Field.event
    | .request | .response => some Field.method
    | .unspecified => none
  let service ← directImage .service a.service
  let _ ← directImage .instance a.instanceId
  let version ← directImage .major a.major
  let resource ← directImage f a.resource
  return (⟨service, resource⟩, version)

/-- The response and its corresponding request have identical direct service fields. -/
theorem directSymmetry (src dst : Address) :
    direct .request src dst = direct .response dst src := by rfl

private def client : Address := ⟨1, 2, 1, 0⟩
private def server : Address := ⟨0x0101, 1, 2, 0x7FFE⟩
#guard direct .request client server = some (⟨0x0101, 0x7FFE⟩, 2)
#guard direct .notification {server with resource := 0x8001} client = some (⟨0x0101, 0x8001⟩, 2)
#guard direct .publish {server with resource := 0x8000} client = none
#guard direct .request client {server with resource := 0x7FFF} = none
#guard directImage .service 0xFFFE = none
#guard directImage .service 0x433F = some 0x433F
#guard validTable .event [0x8002] [(0x8000, 0x8001)]
#guard !validTable .event [0x8001] [(0x8000, 0x8001)]
#guard !validTable .method [2] [(2, 3)]
#guard !validTable .method [] [(1, 0x8001)]

/-- Observations for IN5 after framing, version and type admission (IN1–IN4).
    Delivery refusal here means before exposure with no earlier answer claim. -/
structure Request where
  returnCode : UInt8
  session : UInt16
  method : UInt16
  declaredService : Bool
  knownVersion : Bool
  knownMethod : Bool
  identity : Bool
  admissibleBody : Bool
  duplicate : Bool
  full : Bool
  deliveryRefused : Bool
  deriving DecidableEq

/-- These local counters do not put an error on the wire. -/
inductive Cause where
  | returnCode | session | methodRange | service | identity | body | duplicate | full | delivery
  deriving DecidableEq

/-- A generated RESPONSE is distinguished from silence and from normal handover. -/
inductive Decision where
  | silent (why : Cause)
  | generated (code : UInt8)
  | handover
  deriving DecidableEq

/-- IN5 steps 1–6. A declared method at another version cannot satisfy step 6. -/
def early (r : Request) : Option Decision :=
  if r.returnCode ≠ 0 then some (.silent .returnCode)
  else if r.session = 0 then some (.silent .session)
  else if !eligible .method r.method.toNat then some (.silent .methodRange)
  else if !r.declaredService then some (.silent .service)
  else if !r.knownVersion then some (.generated 0x08)
  else if !r.knownMethod then some (.generated 0x03)
  else none

/-- Stop on the very first applicable cause, including the order within step 7. -/
def judgeRequest (r : Request) : Decision :=
  match early r with
  | some d => d
  | none =>
    if !r.identity then .silent .identity
    else if !r.admissibleBody then .silent .body
    else if r.duplicate then .silent .duplicate
    else if r.full then .silent .full
    else if r.deliveryRefused then .silent .delivery
    else .handover

/-- After the first six gates, a bad body can never yield a wire reply.
    An absent identity wins the counter even if the body also fails. -/
theorem badBodySilent (r : Request) (passed : early r = none) (bad : r.admissibleBody = false) :
    judgeRequest r = .silent (if r.identity then .body else .identity) := by
  cases h : r.identity <;> simp [judgeRequest, passed, h, bad]

/-- Only steps 5 and 6 can generate immediate error replies in IN5. -/
theorem generatedCodes (r : Request) (code : UInt8) (h : judgeRequest r = .generated code) :
    code = 0x08 ∨ code = 0x03 := by
  grind [judgeRequest, early]

private def request : Request := ⟨0, 1, 1, true, true, true, true, true, false, false, false⟩
#guard judgeRequest request = .handover
#guard judgeRequest {request with admissibleBody := false, duplicate := true, full := true} = .silent .body
#guard judgeRequest {request with session := 0, knownVersion := false} = .silent .session
#guard judgeRequest {request with knownVersion := false, admissibleBody := false} = .generated 8
#guard judgeRequest {request with knownMethod := false} = .generated 3
#guard judgeRequest {request with method := 0x8001} = .silent .methodRange

/-- The two fixed64 fields of the original request UUID are preserved in cache. -/
structure UUID where
  msb : UInt64
  lsb : UInt64
  deriving DecidableEq

/-- Scope includes the server endpoint and, under association, the connection.
    The client and session form the 32-bit RequestID. -/
structure Key where
  scope : Nat
  client : UInt16
  session : UInt16
  deriving DecidableEq

/-- Each scope starts at one and skips zero on wrap. -/
def nextSession (last : UInt16) : UInt16 :=
  if last = 0xFFFF then 1 else last + 1

/-- No generated session is zero, even after wrap. -/
theorem nonzeroSession (last : UInt16) : nextSession last ≠ 0 := by
  unfold nextSession
  split
  · decide
  · rename_i ne
    intro h
    have bound : last.toNat < 65536 := last.toNat_lt
    have lt : last.toNat ≠ 65535 := fun e => ne (UInt16.toNat_inj.mp e)
    have eq := congrArg UInt16.toNat h
    simp [UInt16.toNat_add] at eq
    omega

/-- Exclusion policy applies to the strict next candidate after release. -/
inductive Boundary where
  | association | bound (ms : Nat) | cycle
  deriving DecidableEq

/-- Same-scope reuse of an already released next candidate, absent wider holds. -/
def reusable (policy : Boundary) (elapsed : Nat) : Bool :=
  match policy with
  | .association => false
  | .bound d => decide (d < elapsed)
  | .cycle => true

/-- A delayed answer inside the promised bound cannot encounter a reused key. -/
theorem boundExcludes (d elapsed : Nat) (h : elapsed ≤ d) :
    reusable (.bound d) elapsed = false := by simp [reusable, Nat.not_lt.mpr h]

-- SPEC-GAP [L02-GAP-06]: The stock key cannot encode a global UUID injection.
-- Prove injectivity in the live cache, retaining the specified cycle residual.
/-- A finite snapshot of unreleased UUID and scoped wire-key pairs. -/
abbrev Cache := List (UUID × Key)

/-- Look up the active key for an original UUID. -/
def keyFor (u : UUID) : Cache → Option Key
  | [] => none
  | (v, k) :: rest => if u = v then some k else keyFor u rest

/-- Recover the original request UUID from the scoped wire identity. -/
def uuidFor (k : Key) : Cache → Option UUID
  | [] => none
  | (v, key) :: rest => if k = key then some v else uuidFor k rest

/-- Each recorded translation must recover its exact original UUID. -/
def reversible (cache : Cache) : Prop :=
  ∀ u k, (u,k) ∈ cache → keyFor u cache = some k ∧ uuidFor k cache = some u

/-- Allocate only the strict next candidate. Never search past an occupied key.
    Exclusion checking is separate from collisions with live entries. -/
def insert (cache : Cache) (u : UUID) (k : Key) (last : UInt16) (excluded : Bool) :
    Option Cache :=
  if excluded || k.session != nextSession last ||
      (keyFor u cache).isSome || (uuidFor k cache).isSome then none
  else some ((u,k) :: cache)

/-- Insertion into an empty slot preserves both directions of correlation. -/
theorem insertReversible (cache after : Cache) (u k last blocked)
    (good : reversible cache) (h : insert cache u k last blocked = some after) :
    reversible after := by
  unfold insert at h
  split at h <;> try contradiction
  rename_i ok
  simp at ok h
  subst after
  intro v key member
  rcases List.mem_cons.mp member with eq | old
  · cases eq
    simp [keyFor, uuidFor]
  · obtain ⟨forward, back⟩ := good _ _ old
    have dv : v ≠ u := by intro e; subst v; simp_all
    have dk : key ≠ k := by intro e; subst key; simp_all
    simp [keyFor, uuidFor, dv, dk, forward, back]

/-- Distinct live request UUIDs cannot translate to the same scoped RequestID. -/
theorem liveInjective (cache : Cache) (good : reversible cache) (a b : UUID) (k : Key)
    (ha : (a,k) ∈ cache) (hb : (b,k) ∈ cache) : a = b := by
  exact Option.some.inj ((good a k ha).2.symm.trans (good b k hb).2)

private def key : Key := ⟨9, 7, 1⟩
private def aId : UUID := ⟨1, 41⟩
private def bId : UUID := ⟨1, 42⟩
#guard nextSession 0xFFFF = 1
#guard !reusable (.bound 50) 50
#guard reusable (.bound 50) 51
#guard !reusable .association 1000000
#guard reusable .cycle 0
#guard insert [] aId key 0 false = some [(aId, key)]
#guard insert [(aId,key)] bId key 0 false = none
#guard insert [] aId key 0 true = none
#guard insert [] aId key 1 false = none

/-- Finite snapshots can start empty, judgeRequest a checked next candidate, or remove
    released entries. External exclusion also includes any unsettled assignment. -/
inductive Reachable : Cache → Prop where
  | empty : Reachable []
  | add {before after u k last blocked} :
      Reachable before → insert before u k last blocked = some after → Reachable after
  | release {before} (k : Key) :
      Reachable before → Reachable (before.filter (fun row => row.2 != k))

/-- Every successful lookup occurs in the recorded pairs. -/
theorem keyRecorded (cache : Cache) (u k) (h : keyFor u cache = some k) :
    (u, k) ∈ cache := by
  induction cache with
  | nil => contradiction
  | cons row rest ih =>
    rcases row with ⟨v, id⟩
    simp only [keyFor] at h
    split at h
    · simp_all
    · exact List.mem_cons_of_mem _ (ih h)

/-- No two UUIDs in a reachable cache share a key, even across arbitrary
    interleavings of insertions and terminal releases. -/
theorem reachableUnique {cache : Cache} (valid : Reachable cache) :
    ∀ a b k, (a,k) ∈ cache → (b,k) ∈ cache → a = b := by
  induction valid with
  | empty => simp
  | release _ _ ih =>
    intro a b k ha hb
    exact ih a b k (List.mem_filter.mp ha).1 (List.mem_filter.mp hb).1
  | @add before after u key last blocked reached h ih =>
    unfold insert at h
    split at h <;> try contradiction
    rename_i ok
    simp at ok h
    subst after
    have miss : ∀ v, (v,key) ∈ before → (uuidFor key before).isSome := by
      intro v member
      clear ih ok reached
      induction before with
      | nil => contradiction
      | cons row tail inner =>
        rcases row with ⟨w,k⟩
        by_cases e : key = k
        · simp [uuidFor, e]
        · simp [uuidFor, e]
          exact inner (by simpa [e] using member)
    intro a b k ha hb
    rcases List.mem_cons.mp ha with left | left <;>
      rcases List.mem_cons.mp hb with right | right
    · exact congrArg Prod.fst (left.trans right.symm)
    · cases left
      have := miss _ right
      simp_all
    · cases right
      have := miss _ left
      simp_all
    · exact ih a b k left right

/-- UUID-to-key lookup is injective over all successfully translated live IDs. -/
theorem uuidInjective {cache : Cache} (valid : Reachable cache) (a b k)
    (ha : keyFor a cache = some k) (hb : keyFor b cache = some k) : a = b :=
  reachableUnique valid a b k (keyRecorded _ _ _ ha) (keyRecorded _ _ _ hb)

#guard keyFor aId [(aId,key)] = some key
#guard keyFor bId [(aId,key)] = none
#guard uuidFor key [(aId,key)] = some aId
#guard insert [(aId,key)] bId {key with session := 2} 1 false =
  some [(bId,{key with session := 2}),(aId,key)]

/-- Two distinct requests can be live together in one scope. -/
theorem twoLive :
    Reachable [(bId, {key with session := 2}), (aId, key)] := by
  have first : Reachable [(aId,key)] :=
    Reachable.add (u := aId) (k := key) (last := 0) (blocked := false) .empty (by decide)
  exact Reachable.add (u := bId) (k := {key with session := 2})
    (last := 1) (blocked := false) first (by decide)

end UPProtocol.Transport.SomeIp
