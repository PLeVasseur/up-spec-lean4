-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Thm.Profile.Transport.ReturnBank

/-!
# Executable ground tests and concrete regressions for `UPProtocol.Thm.Profile.Transport.ReturnBank`

Relocated from `UPProtocol.Thm.Profile.Transport.ReturnBank` so `UPProtocol/Thm/` holds strictly symbolic parameterized theorems.
-/

namespace UPProtocol

namespace Profile

namespace Transport

namespace ReturnBank
open UPProtocol.Transport
open UPProtocol.Transport.Iceoryx2
open UPProtocol.Profile.Transport.Iceoryx2

/--  empty removal rolls back credit, reservation and pin, with no completion. -/
theorem empty_pop :
    let es := [Action.debit, .reserve, .pin, .pop].map fun a =>
      ({ actor := .transport, action := a, cell := 0, endpoint := ⟨0, 0⟩ } : Event)
    let b := es.foldl step (initial 1 1)
    b.next = 1 ∧ b.debits = 0 ∧ pins b ⟨0, 0⟩ = 0 ∧ b.repayments = [] ∧
      b.cells[0]? = some ({} : Owner) := by decide +kernel

/-- Exhaustion is never confused with an empty queue or a work-bound stop. -/
theorem exhaustion_distinct :
    PullOutcome.hExhausted.code = some .resourceExhausted ∧
      PullOutcome.routeExhausted.code = some .resourceExhausted ∧
      PullOutcome.empty.code = none ∧ PullOutcome.workLimit.code = none ∧
      PullOutcome.hExhausted ≠ .empty := by
  decide

/-- An older retiring publisher wins even against a lower index with two newer arrivals.
An older tag on a different route and an even older sealed endpoint are ineligible. -/
theorem selectRoute_handoff_regression :
    let b := { provision 2 3 ⟨3,3,3⟩ with endpoints :=
      [{ incoming := [(4, some 7), (5, some 7)] },
       { membership := .retiredOpen, incarnation := 9, incoming := [(1, some 8), (2, some 7)] },
       { membership := .sealed, incoming := [(0, some 7)] }] }
    selectRoute b 7 = some ⟨1, 9⟩ ∧ selectRoute b 8 = some ⟨1, 9⟩ ∧
      selectRoute b 6 = none := by decide

/-- Fixture route for the call-level pull checks (route number 7). -/
private def pullRoute : Route :=
  { number := 7, source := ⟨"device1", 0x3BA, 1, 3, 0x9876⟩, storage := .zeroCopy,
    maxBytes := 2, depth := 2, slots := 3, alignment := 1 }

/-- Fixture limits matching the handle. -/
private def pullLimits : Limits := { metadata := 1, payload := 2, alignment := 1 }

/-- A frame refused by the binding's physical checks (zero metadata extent). -/
private def refusedFrame : Frame := ⟨8, header .littleEndian ⟨0, 0, 0, 1⟩, 64, [0]⟩

/-- A frame admitted by the physical and metadata checks. -/
private def admittedFrame : Frame := ⟨8, header .littleEndian ⟨1, 1, 1, 1⟩, 64, [1, 8]⟩

/-- Decoded fixture attributes. -/
private def pullDecode : Bytes → Option Metadata.Decoded := fun _ =>
  let m : Message :=
    { id := ⟨0x03E87000, 0x8000000000000001⟩, source := ⟨"device1", 0x3BA, 1, 3, 0x9876⟩,
      kind := .publish, encoding := some 0 }
  some { attributes := m, present := some true }

/-- Samples with identity below `refusals` are refused, later ones admitted. -/
private def pullFetch (refusals : Nat) : Nat → Frame :=
  fun id => if id < refusals then refusedFrame else admittedFrame

/-- Fixture receiver: one active endpoint, `E = 2H`, the given route budgets and queued samples. -/
private def channelFor (r : Nat) (delivery : Delivery := .pull)
    (methods : List Delivery := [.pull]) (depth : Nat := pullRoute.depth) :
    Option BoundChannel := do
  let ph ← Routes.admitProfileRoute .receive { pullRoute with number := r, delivery, depth }
    { storage := .zeroCopy, methods }
  let decode := fun bytes => if bytes == [0] then none else pullDecode bytes
  (BoundChannel.bind ph pullLimits decode).toOption

private def setup (h active : Nat) (budgets : List (Nat × Nat)) : EndpointProvision :=
  { activeEndpoints := active, extraEndpoints := 2 * h, routeBudgets := budgets,
    aggregateH := h, bounds := ⟨2, 3, 3⟩, subStorage := 100, retStorage := 100 }

private def receiver (h active : Nat) (budgets : List (Nat × Nat)) (work : Nat) :
    Option PullReceiver := do
  let bindings ← budgets.mapM fun p => do
    let ch ← channelFor p.1
    return (⟨ch, work⟩ : PullBinding)
  (provisionPull (setup h active budgets) bindings).toOption

private def arrival (j : Nat := 0) (r : Nat := 7) : Event :=
  { actor := .transport, action := .arrive, endpoint := ⟨j, 0⟩, route := some r }

private def queued (h work : Nat) (budgets : List (Nat × Nat)) (n : Nat) :
    Option PullReceiver := do
  let rx ← receiver h 1 budgets work
  return (List.replicate n (arrival 0)).foldl PullReceiver.step rx

private def delivered : Except UCode (Option Message) → Bool
  | .ok (some _) => true
  | _ => false

private def isEmptyResult : Except UCode (Option Message) → Bool
  | .ok none => true
  | _ => false

private def errorIs (k : UCode) : Except UCode (Option Message) → Bool
  | .error code => code == k
  | _ => false

private def queuedIds (b : Bank) (i : Nat := 0) : List Nat :=
  (b.endpoints[i]?.map (fun e => e.incoming.map Prod.fst)).getD []

/-- Identical bytes in two successive calls still yield two distinct outstanding owners. -/
theorem pullCallOwned_identical_frames :
    ((queued 2 1 [(7, 2)] 2).any fun rx =>
      let (one, a) := pullCallOwned rx 7 (pullFetch 0)
      let (two, b) := pullCallOwned a 7 (pullFetch 0)
      match one, two with
      | .delivered i n first l m, .delivered j k second u v =>
        m == v && i != j && n != k && l == u && first == 0 && second == 1 &&
          b.bank.cells[i]?.any (fun x => x.tenure == n && x.lease == some l) &&
          b.bank.cells[j]?.any (fun x => x.tenure == k && x.lease == some u)
      | _, _ => false) = true := by decide +kernel

private def worker (i tenure : Nat) (action : Action) : Event :=
  { actor := .worker i tenure, action, cell := i }

private def workSteps (rx : PullReceiver) (i : Nat) (steps : List Action) : PullReceiver :=
  let tenure := (rx.bank.cells[i]?.map Owner.tenure).getD 0
  (steps.map (worker i tenure)).foldl PullReceiver.step rx

private def produce : List Action := [.claim, .request, .arbitrate, .grant, .acquire]

private def finish : List Action := [.commit, .finish, .release, .disarm, .decrement, .done]

private def releaseCell (rx : PullReceiver) (i : Nat) : PullReceiver :=
  workSteps rx i (produce ++ finish)

-- Operational observations exclude only the function-valued table. Its exact equality
-- is separately proved for the deployed call and every raw protocol proposal.
private def ledger (b : Bank) :=
  (b.capacity, b.slots, b.activeLimit, b.extraLimit, b.routeBudgets, b.bounds, b.reserved,
    b.refusals, b.cells, b.endpoints, b.next, b.debits, b.arrivals, b.origins, b.archived,
    b.repayments)

private def deniedMethod (methods : List Delivery) (code : UCode) : Bool :=
  (channelFor 7 .retained methods).any fun ch =>
    (provisionPull (setup 1 1 [(7, 1)]) [⟨ch, 1⟩]).toOption.any fun start =>
      let rx := start.step (arrival 0)
      let out := pullCall rx 7 (pullFetch 0)
      errorIs code out.1 && ledger out.2.bank == ledger rx.bank &&
        ledger rx.bank == ledger start.bank &&
        (pullTrace rx 7 (pullFetch 0)).examined == 0

#guard deniedMethod [.retained] .unimplemented

#guard deniedMethod [.pull, .retained] .failedPrecondition

#guard (Routes.admitProfileRoute .receive { pullRoute with zeroLength := false }
  { storage := .zeroCopy, zeroLength := false }).isNone

#guard (channelFor 7).any fun ch =>
  (BoundChannel.bind ch.profile { pullLimits with payload := 1 } ch.decode).isOk == false &&
  !(provisionPull (setup 1 1 [(8, 1)]) [⟨ch, 1⟩]).isOk &&
  !(provisionPull (setup 1 1 [(7, 1)]) [⟨ch, 0⟩]).isOk

#guard !(provisionEndpoints (setup 1 1 [])).isOk

/-- A wrong route cannot consume the last owner. Correct evidence delivers the queued ID. -/
theorem failed_then_retry :
    (queued 1 1 [(7, 1)] 1).any (fun rx =>
      let (err, a) := pullCall rx 8 (pullFetch 0)
      let (result, b) := pullCall a 7 (pullFetch 0)
      errorIs .notFound err && ledger a.bank == ledger rx.bank && a.bank.debits == 0 &&
        routeUsed a.bank 7 == 0 && pins a.bank ⟨0, 0⟩ == 0 && queuedIds a.bank 0 == [0] &&
        delivered result && used b.bank == 1 && routeUsed b.bank 7 == 1 &&
        leaseValid b.bank 0 ⟨0, 0⟩ && queuedIds b.bank 0 == []) = true := by
  decide +kernel

private def sc8 (work : Nat) : Bool :=
  (queued 1 work [(7, 1)] 2).any fun rx =>
    let t := pullTrace rx 7 (pullFetch 1)
    let (o, a) := pullCall rx 7 (pullFetch 1)
    let next := pullCall a 7 (pullFetch 0)
    (if work == 1 then t.stop == .workLimit && isEmptyResult o
      else t.stop == .hExhausted && errorIs .resourceExhausted o) &&
      t.examined == 1 && a.bank.refusals.length == 1 && queuedIds a.bank 0 == [1] &&
      a.bank.debits == 1 && routeUsed a.bank 7 == 1 && a.bank.next == 3 &&
      errorIs .resourceExhausted next.1 && ledger next.2.bank == ledger a.bank

/-- Work precedence and the positive residual control both preserve the successor. -/
theorem sc8_public_results : sc8 1 = true ∧ sc8 2 = true := by decide +kernel

private def elementFrame : Frame := { admittedFrame with region := [0, 8] }

private def crossConnection (retired element : Bool) (work : Nat) : Bool :=
  (receiver 2 2 [(7, 2)] work).any fun start =>
    let first := start.step (arrival 0)
    let drained := if retired then first.step { actor := .transport, action := .retire } else first
    let rx := drained.step (arrival 1)
    let fetch := fun id => if id == 0 then
        (if element then elementFrame else refusedFrame) else admittedFrame
    let t := pullTrace rx 7 fetch
    let (o, q) := pullCall rx 7 fetch
    let cause := match q.bank.refusals with
      | [(0, 7, .binding _)] => !element
      | [(0, 7, .element _)] => element
      | _ => false
    valid q.bank && cause && leaseValid q.bank 0 ⟨0, 0⟩ && queuedIds q.bank 0 == [] &&
      retiredCount q.bank == (if retired then 1 else 0) &&
      (if work == 1 then isEmptyResult o && t.examined == 1 && queuedIds q.bank 1 == [1]
       else delivered o && t.examined == 2 && queuedIds q.bank 1 == [] &&
         leaseValid q.bank 1 ⟨1, 0⟩ && routeUsed q.bank 7 == 2)

#guard crossConnection false false 2 && crossConnection true true 2

#guard crossConnection true false 2 && crossConnection false true 2

#guard crossConnection true true 1 && crossConnection false false 1

-- T11. The refusal and the delivered successor use the same prepared route.
#guard (queued 2 2 [(7, 2)] 2).any fun rx => delivered (pullCall rx 7 (pullFetch 1)).1

#guard (queued 1 3 [(7, 1)] 2).any fun rx =>
  (pullTrace rx 7 (pullFetch 1)).stop == .hExhausted

#guard (queued 2 1 [(7, 2)] 2).any fun rx =>
  let t := pullTrace rx 7 (pullFetch 1)
  t.stop == .workLimit && queuedIds t.bank 0 == [1] && hCredit t.bank

#guard (queued 2 2 [(7, 2)] 0).any fun rx =>
  let t := pullTrace rx 7 (pullFetch 0)
  t.stop == .empty && t.examined == 0 && ledger t.bank == ledger rx.bank

-- An unrelated route cannot consume a queued sample even with the same source and codec.
#guard (queued 2 3 [(7, 1), (8, 1)] 2).any fun rx =>
  let t := pullTrace rx 7 (pullFetch 1)
  let a := (pullCall rx 7 (pullFetch 1)).2
  let (o, b) := pullCall a 8 (pullFetch 0)
  t.stop == .routeExhausted && hCredit a.bank && routeCredit a.bank 8 &&
    isEmptyResult o && ledger b.bank == ledger a.bank && queuedIds a.bank 0 == [1] &&
    (propose rx.bank (arrival 0 9)).isNone &&
    (propose rx.bank { actor := .transport, action := .arrive }).isNone

-- A route-specific FIFO can drain its own traffic behind another route's head.
#guard (receiver 2 1 [(7, 1), (8, 1)] 2).any fun start =>
  let rx := (start.step (arrival 0)).step (arrival 0 8)
  let (o8, a) := pullCall rx 8 (pullFetch 0)
  let (o7, b) := pullCall a 7 (pullFetch 0)
  queuedIds a.bank 0 == [0] && delivered o8 && delivered o7 && routeAttributed b.bank &&
    routeUsed b.bank 7 == 1 && routeUsed b.bank 8 == 1 && used b.bank == 2

-- A valid precharged pin at equality is usable without a second credit.
#guard (queued 1 1 [(7, 1)] 1).any fun rx =>
  (rx.resolve 7).toOption.any fun t =>
    (reserveOwner rx.bank 0 7).any fun a =>
      (acquireOwner a 0 ⟨0, 0⟩).any fun b =>
        (receiveHead b 0 ⟨0, 0⟩ t.entry.channel.handle.route.number (pullFetch 0)).any fun (m, q) =>
          valid b && !leaseValid b 0 ⟨0, 0⟩ && pins b ⟨0, 0⟩ == 1 &&
          (b.cells[0]?.bind Owner.identity).isNone && routeUsed b 7 == 1 &&
          m.isSome && q.debits == 1 && routeUsed q 7 == 1 && leaseValid q 0 ⟨0, 0⟩

#guard (queued 2 1 [(7, 1), (8, 1)] 1).any fun rx =>
  outcome rx.bank { actor := .transport, action := .debit } == .disabled &&
    (rx.resolve 7).toOption.any fun t =>
      (reserveOwner rx.bank 0 8).any fun a =>
        (acquireOwner a 0 ⟨0, 0⟩).isNone &&
        (receiveHead a 0 ⟨0, 0⟩ t.entry.channel.handle.route.number (pullFetch 0)).isNone &&
        (propose a { actor := .transport, action := .pop }).isNone

-- T04 P08: with A = 1, E = 2, H = 1, retired membership never exceeds E; the third retirement is
-- refused at bounded preflight and nothing is retired.
/-- P08 provisioning: `A = 1`, `E = 2`, `H = 1`. -/
private def p08 : EndpointProvision :=
  { activeEndpoints := 1, extraEndpoints := 2, routeBudgets := [(7, 1)], aggregateH := 1,
    bounds := ⟨1, 1, 1⟩, subStorage := 3, retStorage := 3 }

#guard (provisionEndpoints p08).toOption.map (fun b0 =>
  let ev := fun (a : Action) (j : Nat) =>
    ({ actor := .transport, action := a, endpoint := ⟨j, 0⟩ } : Event)
  let b4 := [ev .retire 0, ev .activate 1, ev .retire 1, ev .activate 2].foldl step b0
  retiredCount b4 == 2 && activeCount b4 == 1 && outcome b4 (ev .retire 2) == .disabled &&
    retiredCount (step b4 (ev .retire 2)) == 2) = some true

-- Completion queue (Stage 5): Kc = N is accepted, Kc = N - 1 and S * Kc - 1 storage are refused.
#guard (provisionEndpoints { p08 with bounds := ⟨1, 2, 2⟩, retStorage := 6 }).isOk

#guard match provisionEndpoints { p08 with bounds := ⟨1, 2, 1⟩, retStorage := 6 } with
  | .error (.queueEnvelopeInvalid (.completionBelowPublisher 1 2)) => true
  | _ => false

#guard match provisionEndpoints { p08 with bounds := ⟨1, 2, 2⟩, retStorage := 5 } with
  | .error (.queueEnvelopeInvalid (.insufficientCompletionStorage 5 6)) => true
  | _ => false

/-- T can reclaim DONE without an examination or another repayment. The second sample
is delivered on a new tenure under exactly the original receiver configuration. -/
theorem r04_done_reclaimed_delivers_second_sample :
    (queued 1 1 [(7, 1)] 2).any (fun rx =>
      let t := pullTrace rx 7 (pullFetch 1)
      let a := (pullCall rx 7 (pullFetch 1)).2
      let done := releaseCell a 0
      let (o, after) := pullCall done 7 (pullFetch 1)
      let zero := (done.resolve 7).toOption.any fun ticket =>
        let z := Nat.repeat (advance ticket (pullFetch 1)) 0 ⟨.workLimit, done.bank, 0⟩
        z.stop == .workLimit && ledger z.bank == ledger done.bank && z.examined == 0
      t.stop == .workLimit && valid done.bank && hCredit done.bank && routeCredit done.bank 7 &&
        freeCell done.bank == none && doneCell done.bank == some 0 &&
        done.bank.repayments == [2] && zero && delivered o && valid after.bank &&
        after.bank.repayments == [2] && after.bank.debits == 1 && used after.bank == 1 &&
        routeUsed after.bank 7 == 1 && (a.bank.cells[0]?.map Owner.tenure) == some 2 &&
        (after.bank.cells[0]?.map Owner.tenure) == some 3) = true := by
  decide +kernel

private def twoReady : Option PullReceiver := do
  let rx ← queued 2 2 [(7, 2)] 2
  let a := (pullCall rx 7 (pullFetch 2)).2
  guard (a.bank.refusals.length == 2 && used a.bank == 2)
  return a

-- With no FREE cells, two reclaims surround the physical refusal and valid successor.
private def reclaimBoth : Bool := twoReady.any fun a =>
  let done := releaseCell (releaseCell a 0) 1
  let collected := { actor := Actor.publisher, action := Action.collect : Event }
  let rx := (((done.step collected).step collected).step (arrival 0)).step (arrival 0)
  let t := pullTrace rx 7 (pullFetch 5)
  freeCell rx.bank == none && doneCell rx.bank == some 0 &&
    rx.bank.repayments == [3, 2] && queuedIds rx.bank 0 == [4, 5] && t.examined == 2 &&
    delivered t.stop.publicResult && t.bank.repayments == [3, 2] &&
    (t.bank.cells.map Owner.phase) == [.ready, .live] &&
    t.bank.refusals.map Prod.fst == [4, 1, 0] && routeUsed t.bank 7 == 2

/-- Reclaim both completed cells around one refusal and a successful second pop. -/
theorem two_reclaims : reclaimBoth = true := by decide +kernel

private def collectDenied (rx : PullReceiver) (state : Membership) : Bool :=
  (rx.bank.endpoints[0]?.map Endpoint.membership) == some state &&
    (propose rx.bank { actor := .transport, action := .collect }).isNone &&
    (propose rx.bank { actor := .publisher, action := .collect }).isNone

private def manage (rx : PullReceiver) (action : Action) : PullReceiver :=
  rx.step { actor := .manager ⟨0, 0⟩, action }

private def retirement (rx : PullReceiver) : PullReceiver :=
  [.retire, .seal, .detach].foldl (fun q action => q.step { actor := .transport, action }) rx

private def lifetime : Bool :=
  (queued 1 1 [(7, 1)] 1).any fun rx =>
    let a := (pullCall rx 7 (pullFetch 1)).2
    let c := workSteps a 0 (produce ++ [.commit])
    let released := workSteps c 0 [.finish, .release]
    let inert := workSteps released 0 [.disarm]
    let dec := workSteps inert 0 [.decrement]
    let detached := retirement dec
    let destroying := manage detached .destroy
    let failed := manage destroying .failed
    let ack := manage destroying .acknowledge
    let replaced := ack.step { actor := .transport, action := .replace }
    let done := workSteps replaced 0 [.done]
    let stable := [a, c, released, inert, dec, detached, destroying, failed, ack, replaced, done]
    let l : Lease := ⟨0, 0⟩
    stable.all (fun s =>
      valid s.bank && (s.bank.cells[0]?.bind Owner.identity) == some (0, l, some 7)) &&
    [a, c, released].all (fun s => leaseValid s.bank 0 l && pins s.bank l == 1 &&
      (s.bank.cells[0]?.bind Owner.sample) == some 0) &&
    (c.bank.cells[0]?.bind Owner.custody).isNone &&
    (c.bank.endpoints[0]?.map Endpoint.returned) == some [0] &&
    (c.bank.endpoints[0]?.map Endpoint.producer) == some (.granted 0) &&
    (released.bank.endpoints[0]?.map Endpoint.producer) == some .free &&
    !leaseValid inert.bank 0 l && (inert.bank.cells[0]?.bind Owner.sample).isNone &&
    pins inert.bank l == 1 && pins dec.bank l == 0 && routeUsed dec.bank 7 == 1 &&
    collectDenied detached .detached && collectDenied destroying .destroying &&
    collectDenied failed .failed && collectDenied ack .acknowledged &&
    (propose failed.bank { actor := .transport, action := .replace }).isNone &&
    (failed.bank.endpoints[0]?.map Endpoint.returned) == some [0] &&
    ack.bank.archived == [0] && (ack.bank.endpoints[0]?.map Endpoint.returned) == some [] &&
    (replaced.bank.endpoints[0]?.map Endpoint.incarnation) == some 1 &&
    (propose replaced.bank (arrival 0)).isNone && routeUsed replaced.bank 7 == 1 &&
    done.bank.archived == [0] && done.bank.repayments == [1] && done.bank.debits == 0 &&
    (done.bank.cells[0]?.map Owner.phase) == some .done &&
    (propose done.bank (worker 0 1 .done)).isNone

/-- The old worker can publish DONE after the manager has archived its outstanding ID and
T has replaced that slot. All three destruction states exclude stale collection. -/
theorem replacement_lifetime : lifetime = true := by decide +kernel

private def faultCheck : Bool :=
  twoReady.any fun a =>
    let producing := workSteps a 0 produce
    let fault := fun why => workSteps producing 0 [.fault why]
    let ambiguous := fault .uncertain
    let rollback := fault .uncommittedQuiescent
    let free := fun (rx : PullReceiver) (p : Producer) =>
      rx.bank.endpoints[0]?.any fun e =>
        let forged := setEndpoint rx.bank 0 { e with producer := p }
        !disciplined forged && !valid forged
    let second := workSteps rollback 1 (produce ++ [.commit])
    let held := workSteps ambiguous 1 produce
    [ambiguous, rollback].all (fun rx =>
      valid rx.bank && leaseValid rx.bank 0 ⟨0, 0⟩ && pins rx.bank ⟨0, 0⟩ == 2 &&
      (rx.bank.cells[0]?.map Owner.phase) == some .fault &&
      (rx.bank.cells[0]?.bind Owner.custody) == some 0 && used rx.bank == 2 &&
      routeUsed rx.bank 7 == 2 && (propose rx.bank (worker 0 2 .commit)).isNone &&
      (propose rx.bank (worker 0 2 (.fault .uncertain))).isNone) &&
    (ambiguous.bank.endpoints[0]?.map Endpoint.producer) == some (.granted 0) &&
    (rollback.bank.endpoints[0]?.map Endpoint.producer) == some .free &&
    free ambiguous .free && free ambiguous (.granted 1) && free rollback (.granted 0) &&
    (held.bank.cells[1]?.map Owner.phase) == some .requested &&
    (held.bank.endpoints[0]?.map Endpoint.producer) == some (.granted 0) &&
    valid second.bank && (second.bank.cells[1]?.map Owner.phase) == some .committed &&
    (second.bank.endpoints[0]?.map Endpoint.returned) == some [1]

/-- The uncertain worker retains its grant. Only proved rollback enables the second commit. -/
theorem fault_grant_controls : faultCheck = true := by decide +kernel

-- The same route and bytes can have two different installed decoders. Neither a foreign
-- channel nor a foreign work bound can be supplied at the low-level pinned operation.
private def decoderIsolation : Bool :=
  (channelFor 7).any fun ch =>
    let bind := fun (channel : BoundChannel) =>
      (provisionPull (setup 1 1 [(7, 1)]) [⟨channel, 1⟩]).toOption
    let read := fun (rx : PullReceiver) => do
      let a ← reserveOwner (rx.step (arrival 0)).bank 0 7
      let b ← acquireOwner a 0 ⟨0, 0⟩
      receiveHead b 0 ⟨0, 0⟩ 7 (pullFetch 0)
    (bind ch).any fun yes =>
      (bind { ch with decode := fun _ => none }).any fun no =>
        (read yes).any (fun (m, a) => m.isSome && a.refusals.isEmpty) &&
        (read no).any (fun (m, a) => m.isNone && a.refusals.length == 1) &&
        delivered (pullCall (yes.step (arrival 0)) 7 (pullFetch 0)).1 &&
        isEmptyResult (pullCall (no.step (arrival 0)) 7 (pullFetch 0)).1

#guard decoderIsolation

-- Tamper with only the queued label, then only the populated debit, keeping the same IDs.
#guard (queued 2 2 [(7, 1), (8, 1)] 1).any fun rx =>
  rx.bank.endpoints[0]?.any fun e =>
    let wrong := setEndpoint rx.bank 0 { e with incoming := [(0, some 8)] }
    let a := (pullCall rx 7 (pullFetch 0)).2.bank
    a.cells[0]?.any fun c =>
      let relabeled := setOwner a 0 { c with route := some 8 }
      !routeAttributed wrong && !valid wrong && !routeAttributed relabeled && !valid relabeled

-- Manager-only H=0 retains its separate setup path. Storage is independently width checked.
#guard (Routes.checkSetupEnvelope (Routes.zeroHManagerEnvelope 2 2)).isNone

#guard diagnoseEnvelope 0 2 ⟨1, 2, 2⟩ 0 0 == some (.insufficientSubmissionStorage 0 2)

#guard diagnoseEnvelope 0 2 ⟨1, 2, 2⟩ 2 4 == none

#guard diagnoseEnvelope 1 3 ⟨1, 2, 2⟩ (2^64) 6 == some .widthOverflow

-- A valid sender binding alone cannot authorize even a physically correct receive.
#guard (Routes.admitProfileRoute .sendOnly pullRoute { storage := .zeroCopy }).any fun ph =>
  (BoundChannel.bind ph pullLimits pullDecode).toOption.any fun ch =>
    (provisionPull (setup 1 1 [(7, 1)]) [⟨ch, 2⟩]).toOption.any fun start =>
      let rx := start.step (arrival 0)
      let (o, q) := pullCall rx 7 (pullFetch 0)
      errorIs .failedPrecondition o && ledger rx.bank == ledger q.bank &&
        ledger rx.bank == ledger start.bank && queuedIds q.bank 0 == [] &&
        !leaseValid rx.bank 0 ⟨0, 0⟩

-- Collection and destruction each consume only their own disjoint suffix.
private def archiveSuffix : Bool := twoReady.any fun rx =>
  let done := releaseCell (releaseCell rx 0) 1
  let one := done.step { actor := .publisher, action := .collect }
  let manager := manage (retirement one) .destroy
  let ack := manage manager .acknowledge
  let next := ack.step { actor := .transport, action := .replace }
  (propose done.bank { actor := .transport, action := .collect }).isNone &&
    one.bank.archived == [0] && (one.bank.endpoints[0]?.map Endpoint.returned) == some [1] &&
    ack.bank.archived == [1, 0] && next.bank.archived == [1, 0] && valid next.bank &&
    (propose next.bank { actor := .publisher, action := .collect }).isNone

/-- Publication and successful destruction archive disjoint samples exactly once. -/
theorem archive_suffix_once : archiveSuffix = true := by decide +kernel

private def transportEvent (action : Action) (i j : Nat) : Event :=
  { actor := .transport, action, cell := i, endpoint := ⟨j, 0⟩ }

/-- Both forks spend the same last credit. Slot 0 is retired with a faulted producer
and a queued successor on route 17. Only slot 1 can supply route 19. -/
theorem route_pin_forks :
    (provisionEndpoints (setup 2 2 [(17, 1), (19, 1)])).toOption.any (fun initialBank =>
      let b := [arrival 0 17, arrival 0 17, transportEvent .retire 0 0, arrival 1 19].foldl
        step initialBank
      (reserveOwner b 0 17).any fun first =>
        let live := [transportEvent .pin 0 0, transportEvent .pop 0 0].foldl step first
        let ready := step live { actor := .holder 0, action := .drop }
        let held := ((produce ++ [Action.fault .uncertain]).map (worker 0 3)).foldl step ready
        (reserveOwner held 1 19).any fun reserved =>
          let wrong := transportEvent .pin 1 0
          let denied := step reserved wrong
          let cancelled := step denied (transportEvent .cancel 1 0)
          let right := step reserved (transportEvent .pin 1 1)
          let popped := step right (transportEvent .pop 1 1)
          valid reserved && !hCredit reserved && !routeCredit reserved 17 &&
          selectRoute reserved 19 == some ⟨1, 0⟩ && retiredCount reserved == 1 &&
          (reserved.cells[0]?.map Owner.faults) == some [.uncertain] &&
          (reserved.endpoints[0]?.map Endpoint.producer) == some (.granted 0) &&
          outcome reserved wrong == .disabled && ledger denied == ledger reserved &&
          pins denied ⟨0, 0⟩ == 1 && (denied.cells[1]?.map Owner.phase) == some .reserved &&
          ledger cancelled == ledger { held with next := reserved.next } &&
          routeUsed cancelled 19 == 0 && hCredit cancelled && queuedIds cancelled 1 == [2] &&
          valid popped && routeAttributed popped && pins popped ⟨1, 0⟩ == 1 &&
          (popped.cells[1]?.map Owner.phase) == some .live &&
          (popped.cells[1]?.bind Owner.identity) == some (2, ⟨1, 0⟩, some 19) &&
          popped.debits == 2 && routeUsed popped 19 == 1 && queuedIds popped 1 == [] &&
          queuedIds popped 0 == [1] && popped.endpoints[0]? == held.endpoints[0]?) = true := by
  decide +kernel

/-- A different tag arriving between an empty pin and pop cannot strand that pin. -/
theorem interleaved_pin_rollback :
    (provisionEndpoints (setup 2 1 [(17, 1), (19, 1)])).toOption.any (fun b =>
      (reserveOwner b 0 19).any fun a =>
        (acquireOwner a 0 ⟨0, 0⟩).any fun pinned =>
          let changed := step pinned (arrival 0 17)
          let pop := transportEvent .pop 0 0
          let after := step changed pop
          valid changed && pins changed ⟨0, 0⟩ == 1 && outcome changed pop == .applied &&
          queuedIds changed 0 == [1] && changed.endpoints == after.endpoints &&
          after.cells == b.cells && pins after ⟨0, 0⟩ == 0 && after.debits == 0 &&
          routeUsed after 19 == 0 && after.repayments == [] && valid after) = true := by
  decide +kernel

private def queueChannel (r depth : Nat) (policy : Overflow := .refuse)
    (dir : Metadata.Direction := .receive) : Option BoundChannel := do
  let ph ← Routes.admitProfileRoute dir { pullRoute with number := r, depth, policy }
    { storage := .zeroCopy }
  (BoundChannel.bind ph pullLimits pullDecode).toOption

private def queueSetup (q active : Nat) (budgets : List (Nat × Nat)) : EndpointProvision :=
  { setup 2 active budgets with bounds := ⟨q, 4, 4⟩ }

/-- Lookup still reports the method error for the sender. The sole slot remains free
for real traffic, including normal drainage of that traffic through retirement. -/
theorem send_only_cannot_block :
    (queueChannel 17 1 .refuse .sendOnly).any (fun sender =>
      (queueChannel 19 1).any fun receiverChannel =>
        let ep := queueSetup 1 1 [(17, 1), (19, 1)]
        (provisionPull ep [⟨sender, 1⟩, ⟨receiverChannel, 1⟩]).toOption.any fun start =>
          let denied := start.step (arrival 0 17)
          let full := denied.step (arrival 0 19)
          let (err, unchanged) := pullCall full 17 (pullFetch 0)
          let retired := unchanged.step (transportEvent .retire 0 0)
          let (msg, live) := pullCall retired 19 (pullFetch 0)
          let ready := live.step { actor := .holder 0, action := .drop }
          let sealed := (releaseCell ready 0).step (transportEvent .seal 0 0)
          outcome start.bank (arrival 0 17) == .disabled &&
          ledger denied.bank == ledger start.bank &&
          full.bank.arrivals == [0] && queuedIds full.bank 0 == [0] &&
          errorIs .failedPrecondition err && ledger unchanged.bank == ledger full.bank &&
          delivered msg && queuedIds live.bank 0 == [] && routeUsed live.bank 19 == 1 &&
          routeUsed live.bank 17 == 0 && leaseValid live.bank 0 ⟨0, 0⟩ &&
          valid sealed.bank && (sealed.bank.endpoints[0]?.map Endpoint.membership) ==
            some .sealed) = true := by
  decide +kernel

private def rejectedSetting (ep : EndpointProvision) (ch : BoundChannel) : Bool :=
  ch.checkPull.isOk && match provisionPull ep [⟨ch, 1⟩] with
    | .error .invalidArgument => true
    | _ => false

/-- An admitted eviction channel cannot silently become refuse-newest. A deeper FIFO
cannot use an undersized connection. At equal depth, spare publisher room does not let
an arrival displace the tail retained by a one-examination call. -/
theorem queue_settings_and_tail :
    (queueChannel 17 2 .evict).any (fun evict =>
      (queueChannel 17 2).any fun refuse =>
        let ep := queueSetup 2 1 [(17, 2)]
        rejectedSetting ep evict && rejectedSetting (queueSetup 1 1 [(17, 2)]) refuse &&
        (provisionPull ep [⟨refuse, 1⟩]).toOption.any fun start =>
          let first := arrival 0 17
          let rx := (start.step first).step first
          let t := pullTrace rx 17 (pullFetch 1)
          let (o, a) := pullCall rx 17 (pullFetch 1)
          let full := a.step first
          let denied := full.step first
          let (msg, after) := pullCall denied 17 (pullFetch 1)
          isEmptyResult o && t.examined == 1 && t.stop == .workLimit &&
          queuedIds a.bank 0 == [1] && queuedIds full.bank 0 == [1, 3] &&
          (full.bank.endpoints[0]?.any fun e => occupied full.bank ⟨0, 0⟩ e == 3) &&
          outcome full.bank first == .disabled && ledger denied.bank == ledger full.bank &&
          denied.bank.next == 4 && delivered msg && queuedIds after.bank 0 == [3] &&
          (after.bank.cells[1]?.bind Owner.sample) == some 1 && valid after.bank) = true := by
  decide +kernel

/-- Depth two in a shared Q of three. After a work stop the retained tail leaves
one place for a refill. At depth only another tag may use the spare physical room. -/
theorem smaller_depth_after_bound :
    (queueChannel 17 2).any (fun left =>
      (queueChannel 19 1).any fun right =>
        let ep := queueSetup 3 2 [(17, 1), (19, 1)]
        (provisionPull ep [⟨left, 1⟩, ⟨right, 1⟩]).toOption.any fun start =>
          let rx := (start.step (arrival 0 17)).step (arrival 1 17)
          let t := pullTrace rx 17 (pullFetch 1)
          let (o, a) := pullCall rx 17 (pullFetch 1)
          let full := a.step (arrival 0 17)
          let refused := full.step (arrival 1 17)
          let shared := refused.step (arrival 1 19)
          let (msg, after) := pullCall shared 19 (pullFetch 1)
          t.stop == .workLimit && t.examined == 1 && isEmptyResult o &&
          queuedIds a.bank 1 == [1] && queuedIds full.bank 0 == [3] &&
          outcome full.bank (arrival 1 17) == .disabled &&
          ledger refused.bank == ledger full.bank &&
          queuedIds shared.bank 1 == [1, 4] && outcome shared.bank (arrival 0 19) == .disabled &&
          delivered msg && queuedIds after.bank 1 == [1] && queuedIds after.bank 0 == [3] &&
          valid after.bank) = true := by
  decide +kernel

private def depthReceiver (active : Nat) : Option PullReceiver := do
  let ch ← channelFor 7
  let ep := { setup 4 active [(7, 4)] with bounds := ⟨2, 4, 4⟩ }
  (provisionPull ep [⟨ch, 1⟩]).toOption

/-- After a work stop and refill, retirement preserves both entries. Activating a
replacement publisher cannot mint ID 4. Draining one entry makes one place available. -/
theorem publisher_turnover_depth :
    (depthReceiver 1).any (fun start =>
      let rx := (start.step (arrival 0)).step (arrival 0)
      let (stop, tail) := pullCall rx 7 (pullFetch 1)
      let full := tail.step (arrival 0)
      let retired := full.step (transportEvent .retire 0 0)
      let active := retired.step (transportEvent .activate 0 1)
      let denied := active.step (arrival 1)
      let (first, room) := pullCall denied 7 (pullFetch 1)
      let refill := room.step (arrival 1)
      let (second, last) := pullCall refill 7 (pullFetch 1)
      let (third, empty) := pullCall last 7 (pullFetch 1)
      isEmptyResult stop && queuedIds tail.bank 0 == [1] && queuedIds full.bank 0 == [1, 3] &&
      activeCount active.bank == 1 && retiredCount active.bank == 1 &&
      outcome active.bank (arrival 1) == .disabled && ledger denied.bank == ledger active.bank &&
      denied.bank.next == 4 && queuedIds denied.bank 0 == [1, 3] && queuedIds denied.bank 1 == [] &&
      delivered first && queuedIds room.bank 0 == [3] && queuedIds refill.bank 1 == [5] &&
      routeQueued refill.bank (some 7) == 2 && outcome refill.bank (arrival 1) == .disabled &&
      delivered second && queuedIds last.bank 0 == [] && queuedIds last.bank 1 == [5] &&
      delivered third && routeQueued empty.bank (some 7) == 0 && valid empty.bank) = true := by
  decide +kernel

/-- With two active publishers the second has physical room, but both offers are
disabled. Even an otherwise valid raw ledger with that third ID fails deployment. -/
theorem active_publishers_depth :
    (depthReceiver 2).any (fun start =>
      let full := (start.step (arrival 0)).step (arrival 0)
      let offer := arrival 1
      let denied := (full.step offer).step offer
      let t := pullTrace denied 7 (pullFetch 1)
      let (stop, tail) := pullCall denied 7 (pullFetch 1)
      let (msg, empty) := pullCall tail 7 (pullFetch 1)
      let raw := step { full.bank with bindings := [] } offer
      let over := { raw with bindings := full.bindings }
      outcome full.bank offer == .disabled && ledger denied.bank == ledger full.bank &&
      denied.bank.next == 2 && queuedIds denied.bank 0 == [0, 1] && queuedIds denied.bank 1 == [] &&
      t.stop == .workLimit && t.examined == 1 && isEmptyResult stop && valid tail.bank &&
      queuedIds tail.bank 0 == [1] && queuedIds tail.bank 1 == [] &&
      delivered msg && routeQueued empty.bank (some 7) == 0 && valid empty.bank &&
      valid raw && queuedIds over 1 == [2] && routeQueued over (some 7) == 3 &&
      !routeAttributed over && !valid over) = true := by
  decide +kernel

private def heldAfterStore (b : Bank) : Bool :=
  let l : Lease := ⟨0, 0⟩
  valid b && leaseValid b 0 l && pins b l == 2 && b.debits == 2 && used b == 2 &&
    routeUsed b 7 == 2 && b.repayments == [] && doneCell b == none &&
    (b.cells[0]?.bind Owner.liveRecord) == some (0, l, some 7) &&
    (b.cells[0]?.map Owner.phase) == some .fault &&
    (b.cells[0]?.map Owner.faults) == some [.uncertain] &&
    (b.cells[0]?.bind Owner.custody).isNone &&
    (b.cells[1]?.map Owner.phase) == some .requested &&
    (b.endpoints[0]?.map Endpoint.producer) == some (.granted 0) &&
    (b.endpoints[0]?.map Endpoint.requests) == some [1] &&
    ([Action.commit, .finish, .release, .disarm, .decrement, .done, .fault .uncertain,
      .fault .uncommittedQuiescent].all fun op => (propose b (worker 0 2 op)).isNone) &&
    ([Action.arbitrate, .grant, .acquire, .commit].all fun op =>
      (propose b (worker 1 3 op)).isNone) &&
    (propose b (transportEvent .reclaim 0 0)).isNone

private def lostResponse : Bool :=
  twoReady.any fun a =>
    let first := workSteps a 0 produce
    let waiting := workSteps first 1 [.claim, .request]
    let full := waiting.step (arrival 0)
    let stored := workSteps full 0 [.commit]
    let lose := worker 0 2 (.fault .uncertain)
    let take : Event := { actor := .publisher, action := .collect }
    let fault := stored.step lose
    let collected := fault.step take
    let early := (stored.step take).step lose
    let recycled := collected.step (arrival 0)
    let confirmed := workSteps stored 0 [.finish, .release, .disarm, .decrement, .done]
    let before := full.step lose
    outcome before.bank take == .disabled && (before.bank.cells[0]?.bind Owner.custody) == some 0 &&
    outcome stored.bank (worker 0 2 (.fault .uncommittedQuiescent)) == .disabled &&
    outcome stored.bank lose == .applied && outcome fault.bank take == .applied &&
    (fault.bank.endpoints[0]?.map Endpoint.returned) == some [0] &&
    fault.bank.archived == [] && heldAfterStore fault.bank &&
    outcome fault.bank (arrival 0) == .disabled &&
    ledger early.bank == ledger collected.bank && heldAfterStore collected.bank &&
    collected.bank.archived == [0] && (collected.bank.endpoints[0]?.map Endpoint.returned) ==
      some [] && outcome collected.bank take == .disabled &&
    queuedIds recycled.bank 0 == [4, 5] && heldAfterStore recycled.bank &&
    confirmed.bank.repayments == [2] && confirmed.bank.debits == 1 &&
    (confirmed.bank.endpoints[0]?.map Endpoint.producer) == some .free &&
    (confirmed.bank.cells[0]?.map Owner.phase) == some .done && valid confirmed.bank &&
    (fault.bank.endpoints[0]?.any fun e =>
      let forge := fun p => setEndpoint fault.bank 0 { e with producer := p }
      let requeued := setEndpoint fault.bank 0
        { e with returned := [], incoming := (0, some 7) :: e.incoming }
      !valid (forge .free) && !valid (forge (.granted 1)) &&
      conserved requeued && !routeAttributed requeued && !valid requeued &&
      (fault.bank.cells[0]?.any fun c =>
        !valid (setOwner fault.bank 0 { c with custody := some 0 })))

/-- Both orders of fault recording and collection converge. Recycling restores publisher
room without releasing the worker, its grant, its lease, n or either owner charge. -/
theorem published_uncertainty : lostResponse = true := by decide +kernel

/-- A genuinely populated route-8 pin cannot authorize a route-7 receive. -/
theorem pinned_route_isolation :
    (receiver 2 1 [(7, 1), (8, 1)] 1).any (fun start =>
      let rx := (start.step (arrival 0 7)).step (arrival 0 8)
      (reserveOwner rx.bank 0 8).any fun a =>
        (acquireOwner a 0 ⟨0, 0⟩).any fun b =>
          (receiveHead b 0 ⟨0, 0⟩ 7 (pullFetch 0)).isNone &&
          (receiveHead b 0 ⟨0, 0⟩ 8 (pullFetch 0)).any fun (msg, after) =>
            msg.isSome && queuedIds after 0 == [0] && routeUsed after 7 == 0 &&
            routeUsed after 8 == 1 && valid after) = true := by
  decide +kernel

private def rescan (work : Nat) : Bool :=
  (channelFor 7 (depth := 3)).any fun ch =>
    let ep := { setup 3 2 [(7, 3)] with bounds := ⟨3, 4, 4⟩ }
    (provisionPull ep [⟨ch, work⟩]).toOption.any fun start =>
      let rx := [arrival 0, transportEvent .retire 0 0, arrival 1, transportEvent .activate 0 2,
        arrival 2].foldl PullReceiver.step start
      let fetch := fun i => if i == 0 then refusedFrame else
        if i == 1 then elementFrame else admittedFrame
      let t := pullTrace rx 7 fetch
      let (msg, after) := pullCall rx 7 fetch
      let causes := match after.bank.refusals with
        | [(1, 7, .element _), (0, 7, .binding _)] => true
        | _ => false
      causes && t.examined == work && routeUsed after.bank 7 == work &&
        valid after.bank && queuedIds after.bank 0 == [] && queuedIds after.bank 1 == [] &&
        (if work == 2 then
          let (next, last) := pullCall after 7 fetch
          isEmptyResult msg && t.stop == .workLimit && queuedIds after.bank 2 == [2] &&
            delivered next && leaseValid last.bank 2 ⟨2, 0⟩
         else delivered msg && queuedIds after.bank 2 == [] && leaseValid after.bank 2 ⟨2, 0⟩)

/-- With two refusals on different connections, only the installed work bound determines
whether the newly active connection supplies this call or the next one. -/
theorem three_connection_rescan : rescan 2 = true ∧ rescan 3 = true := by decide +kernel

/-- Test the width boundary at setup without attempting a maximum-length call. -/
theorem setup_work_boundary :
    let build := fun n => (receiver 1 1 [(7, 1)] n).isSome
    build 0 = false ∧ build (2^64 - 1) = true ∧ build (2^64) = false := by decide +kernel

end ReturnBank

end Transport

end Profile

end UPProtocol
