import UPProtocol.Spec.Transport.Delivery

/-!
# Owned allocation, copies and consuming transfers

## Main definitions

`Arena`, `allocate`, `send`, `receive`, `replacePayload`, `release`, `releaseSender`,
`typedSend`, `readHeld`, `pullScan`, `pullFirstAdmitted`.

## Main theorems

See `UPProtocol.Thm.Transport.Custody` for proofs of the following results.
`copy_events`, `consume_once`, `mutation_isolated`, `release_final`, `sender_release_final`,
`borrowed_stable`, `typed_route_first`, `typed_codec_status`, `pull_admitted_delivered`,
`pull_skips_rejected_delivers_first_admitted`, `pullFirstAdmitted_never_exhausted`,
`pull_early_stop_reports_code`.

## up-spec References

* `up-l1/utransport-owned/overview-and-send.adoc`
  * `req~utransport-owned-send-one-copy~1`
  * `req~utransport-owned-send-no-access-after~1`
* `up-l1/utransport-owned/receive-and-teardown.adoc`
  * `req~utransport-owned-receive-one-copy~1`
  * `req~utransport-owned-pull-least-recent~1`
* `up-l1/utransport-owned/wire-formats-and-library-duties.adoc`
  * `req~sdk-owned-frame-pull-admitted-frame-delivered~2`
-/

namespace UPProtocol.Transport.Owned

/-- Allocation roles in a common monotonically numbered arena. -/
inductive Block where
  /-- Live caller storage. -/
  | sender (sample : Sample)
  /-- Private middleware copy. -/
  | middleware (message : Message)
  /-- Private receiving allocation. -/
  | receiver (message : Message) (ticket : Ticket)
  deriving DecidableEq

/-- Nonempty payload copies have a source, destination and exact physical byte count. -/
structure Copy where
  /-- Original block number. -/
  source : Nat
  /-- New independent block number. -/
  destination : Nat
  /-- Logical payload bytes actually copied. -/
  bytes : Nat
  deriving DecidableEq

/-- The high-water mark is never decremented, even when a block is released. -/
structure Arena where
  /-- Route fixed when the first frame or control attaches to this arena. -/
  bound : Option Route := none
  /-- First unissued block index. -/
  next : Nat := 0
  /-- Current block owners. -/
  live : List (Nat × Block) := []
  /-- Nonempty transfer events, newest first. -/
  copies : List Copy := []
  /-- Route queue and callbacks. -/
  port : Port := {}
  deriving DecidableEq

/-- Invalidate one handle without recycling its identity. -/
def erase (a : Arena) (id : Nat) : Arena :=
  { a with live := a.live.filter (·.1 != id) }

/-- Install a new private sender value after route-bound checks. -/
def allocate (h : Handle) (a : Arena) (m : Message) : Option (Nat × Arena) := do
  guard (a.bound.all (· == h.route))
  guard (!a.port.closed && h.route.storage == .owned && h.route.accepts m)
  let s : Sample := { message := m }
  let written ← s.write m (if h.route.wire == .serialized then .wire else .fields)
  let readySample ← written.fill h h.capability.complement
  let b := { a with bound := some h.route, next := a.next + 1 }
  return (a.next, { b with live := (a.next,.sender readySample) :: a.live })

/-- A semantic transfer of present-empty data has no byte-copy event. -/
def copyTo (a : Arena) (source : Nat) (m : Message) (target : Block) : Arena :=
  let copies := if m.bytes.isEmpty then a.copies else ⟨source,a.next,m.bytes.length⟩ :: a.copies
  { a with next := a.next + 1, live := (a.next,target) :: a.live, copies }

/-- Undelivered copies are reclaimed after last dequeue, eviction, detach or teardown. -/
def collect (a : Arena) : Arena :=
  let keep := fun (entry : Nat × Block) => match entry.2 with
    | .middleware _ => a.port.queued.any (·.key.index == entry.1)
    | _ => true
  { a with live := a.live.filter keep }

/-- Only the live sender can offer a value. An acknowledged transfer ends that owner: on
success the Library disposes of the sender block as part of the same step. After a
refusal the sender stays live and may retry or be abandoned with `releaseSender`. -/
def send (h : Handle) (a : Arena) (id : Nat) (event : Signal) : UCode × Arena :=
  if a.port.closed || h.route.storage != .owned || a.bound != some h.route then
    (.notFound,a)
  else match a.live.lookup id with
    | some (.sender s) =>
      if id ≥ a.next || !h.route.accepts s.message || (consume h s .send).isNone then
        (.invalidArgument,a)
      else
        let k : Key := ⟨h.route.number, a.next, 1⟩
        let result := publish h.route a.port k event
        if result.code ≠ .ok ∧ result.exposed.isEmpty then (result.code,a)
        else
          let b := copyTo a id s.message (.middleware s.message)
          let after := if result.code = .ok then erase b id else b
          (result.code, collect { after with port := result.port })
    | _ => (.failedPrecondition,a)

/-- Whether handle `h` matches this Owned arena's storage and bound route (ignoring closed
state so teardown still checks the callback barrier on a closed route). -/
def routeMatches (h : Handle) (a : Arena) : Bool :=
  h.route.storage == .owned && a.bound.all (· == h.route)

/-- An arrived copy receives an independently allocated handle, even on a push. -/
def receive (h : Handle) (a : Arena) (i : Nat) (push : Bool) (event := Signal.normal) :
    Except UCode (Option Nat × Arena) := do
  if !routeMatches h a then throw .notFound
  let (t,p) ← takeNext h a.port i push event
  let some ticket := t | return (none,a)
  let src := ticket.key.index
  let some (.middleware m) := a.live.lookup src | throw .dataLoss
  if src ≥ a.next || ticket.key.route != h.route.number || !h.route.accepts m then
    throw .dataLoss
  let b := copyTo { a with port := p } src m (.receiver m ticket)
  return (some a.next, collect b)

/-- Only live receiver blocks with held tickets can be read. -/
def read (a : Arena) (id : Nat) : Option Message := do
  let some (.receiver m t) := a.live.lookup id | none
  guard (a.port.held.contains t)
  return m

/-- Private mutable storage, incapable of updating another arena index. This is a client step
(user or test code holding the frame), never a binding step. Binding steps are `manage`, whose
effect on a held receiver block is proved stable in `borrowed_stable`. -/
def replacePayload (a : Arena) (id : Nat) (bs : Bytes) : Option Arena :=
  match a.live.lookup id with
  | some (.receiver m t) =>
    if a.port.held.contains t && m.payload.isSome && bs.length == m.bytes.length then
      let block := Block.receiver { m with payload := some bs } t
      some { a with live := (id,block) :: (erase a id).live }
    else none
  | _ => none

/-- Revoke read authority for a live receiver block and enqueue its deferred return without
running physical cleanup yet. -/
def revoke (h : Handle) (a : Arena) (id : Nat) : Option (Ticket × Arena) := do
  let some (.receiver _ t) := a.live.lookup id | none
  guard (a.bound == some h.route)
  let pending ← drop h a.port t
  return (t, { erase a id with port := pending })

/-- Complete physical cleanup for a previously revoked deferred return ticket. -/
def completeDeferred (h : Handle) (a : Arena) (t : Ticket) : Option Arena := do
  guard (a.bound == some h.route)
  let done ← cleanup a.port t
  return { a with port := done }

/-- Explicit release removes only the retained frame and its own charge. -/
def release (h : Handle) (a : Arena) (id : Nat) : Option Arena := do
  let some (.receiver _ t) := a.live.lookup id | none
  guard (a.bound == some h.route)
  let pending ← drop h a.port t
  let done ← cleanup pending t
  return { erase a id with port := done }

/-- Fuel-explicit FIFO pull scan (`req~sdk-owned-frame-pull-admitted-frame-delivered~2`,
`req~sdk-owned-frame-pull-rejected-outcome~2`): dequeues queued frames in FIFO order, releasing
each frame rejected by Library receive checks (`accepts`) once without delivering it, and ends
the attempt with the first admitted frame (`some id`). Returns the successor arena alongside
every outcome, including `UCode.ResourceExhausted` on early stop and propagated binding errors
after prior rejections, so released rejected tickets stay gone and the remaining FIFO suffix is
preserved for subsequent attempts. -/
def pullScan (h : Handle) (a : Arena) (i : Nat) (accepts : Message → Bool)
    (event : Signal) : Nat → Except UCode (Option Nat) × Arena
  | 0 => (.error .resourceExhausted, a)
  | n + 1 =>
    match receive h a i false event with
    | .error e => (.error e, a)
    | .ok (none, a1) => (.ok none, a1)
    | .ok (some id, a1) =>
      match read a1 id with
      | some m =>
        if accepts m then (.ok (some id), a1)
        else
          let a2 := (release h a1 id).getD a1
          pullScan h a2 i accepts event n
      | none => (.error .dataLoss, a1)

/-- Nonblocking FIFO pull attempt (`req~sdk-owned-frame-pull-admitted-frame-delivered~2`): the
public, total entry point. The examination budget is fixed internally at one more than the
number of queued frames, which `pullFirstAdmitted_never_exhausted` proves sufficient, so the
attempt never stops early and never returns empty while an admitted frame is queued. -/
def pullFirstAdmitted (h : Handle) (a : Arena) (i : Nat) (accepts : Message → Bool)
    (event := Signal.normal) : Except UCode (Option Nat) × Arena :=
  pullScan h a i accepts event (a.port.queued.length + 1)

/-- Route-checked sender release: abandon a live, unsent or refused sender block.
It is single use, copies nothing and never touches another index or the route port. -/
def releaseSender (h : Handle) (a : Arena) (id : Nat) : Option Arena := do
  let some (.sender _) := a.live.lookup id | none
  guard (a.bound == some h.route)
  return erase a id

/-- Callback completion ends borrowed storage only, preserving any unrelated pending returns.
When no callback is running, this transition is inert. -/
def returned (h : Handle) (a : Arena) : Arena :=
  if a.bound != some h.route then a else
  match a.port.running with
  | none => a
  | some c =>
    let p := finishCall h a.port
    let p' := if h.route.delivery == .borrowed then (cleanup p c.ticket).getD p else p
    let keep := fun (entry : Nat × Block) => match entry.2 with
      | .receiver _ t => p'.held.contains t
      | _ => true
    { a with live := a.live.filter keep, port := p' }

/-- Route controls cancel undelivered copies without taking back a held frame. Foreign or
non-Owned handles fail with `NotFound` for sink operations and are a safe no-op (`Ok`) for
`close`, while a matching closed route still checks the outside callback barrier. -/
def manage (h : Handle) (a : Arena) (cmd : Control)
    (caller : Option Callback := none) : Option UCode × Arena :=
  if !routeMatches h a then (some (unknown .library true cmd), a) else
  let (code,p) := control h a.port .library cmd caller
  if code == some .ok then (code, collect { a with port := p, bound := some h.route })
  else (code,a)

/-- Ownership and route identity are checked before sizing or any codec call. -/
def routeKnown (h : Handle) (a : Arena) : Bool :=
  !a.port.closed && routeMatches h a

/-- Outcome of `typedSend`: status code, post-operation arena, and the caller's retained sender
block identity whenever `send` was entered and ended with an error
(`req~sdk-handoff-send-failure-frame-kept~1`, `req~sdk-handoff-send-failure-frame-unchanged~1`). -/
structure TypedSendResult where
  /-- Operation status code. -/
  code : UCode
  /-- Post-operation arena (unchanged on pre-send failure; post-send arena once `send` runs). -/
  arena : Arena
  /-- Original sender block ID retained for retry or `releaseSender` on send error; `none` on
  success or pre-send failure. -/
  retained : Option Nat := none
  deriving DecidableEq

/-- Encode to a new private block and submit it. A pre-send refusal leaves no live allocation
and reports its typed reason. Once `send` is entered, success consumes the sender block, while
any send error preserves the post-send arena and returns the original sender ID unchanged for
retry or `releaseSender`. -/
def typedSend (h : Handle) (a : Arena) (attrs : Message) (size : Nat)
    (codec : Encoder) (event : Signal) : TypedSendResult :=
  if !routeKnown h a then ⟨.notFound, a, none⟩
  else if size > h.route.maxBytes then ⟨.outOfRange, a, none⟩
  else
    match codec size with
    | .error f => ⟨f.status, a, none⟩
    | .ok bs =>
      let block := do
        guard (bs.length == size)
        allocate h a { attrs with encoding := some h.route.encoding, payload := some bs }
      match block with
      | none => ⟨.invalidArgument, a, none⟩
      | some (id, b) =>
        let (code, c) := send h b id event
        if code = .ok then ⟨code, c, none⟩ else ⟨code, c, some id⟩

/-- Sender consumption histories retain failed attempts and permit retries after exposure. -/
def attempts (h : Handle) (id : Nat) (a : Arena) : List Signal → List UCode
  | [] => []
  | e :: es =>
    let (code,b) := send h a id e
    code :: attempts h id b es

/-- A successful all-route teardown also frees undelivered middleware copies. -/
def stop (xs : List Arena) (caller : Option Callback) : Option UCode × List Arena :=
  let code := (teardown (xs.map Arena.port) caller).1
  if code == some .ok then (code,xs.map (fun a => collect { a with port := a.port.close }))
  else (code,xs)

/-- Run a reader only on this route's live receiver allocation. -/
def readHeld (h : Handle) (a : Arena) (id : Nat) (typed : Bool) (decode : Decoder) : Read :=
  if a.bound != some h.route then ⟨.notFound,0,none⟩
  else match read a id with
    | some m => readFrame h m typed decode
    | none => ⟨.failedPrecondition,0,none⟩

/-- Checked entry point for a bound Owned arena. Select exactly once before allocating
the private copy. Unknown and foreign routes cannot consume queue entries. -/
def receiveChecked (h : Handle) (a : Arena) (i : Nat) (push : Bool) (event := Signal.normal) :
    Except UCode (Option Nat × Arena) := do
  if !routeMatches h a || a.bound != some h.route then throw .notFound
  let (t,p) ← takeNextChecked h a.port i push event
  let some ticket := t | return (none,a)
  let src := ticket.key.index
  let some (.middleware m) := a.live.lookup src | throw .dataLoss
  if src ≥ a.next || ticket.key.route != h.route.number || !h.route.accepts m then
    throw .dataLoss
  return (some a.next, collect (copyTo { a with port := p } src m (.receiver m ticket)))

end UPProtocol.Transport.Owned
