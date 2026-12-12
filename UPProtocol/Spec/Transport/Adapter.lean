import UPProtocol.Spec.Transport.Routes

/-!
# Classic and frame adapter offers, refusals and custody

## Main definitions

`Offer`, `Ledger`, `deposit`, `supports`, `reasons`, `cross`.

## Main theorems

See `UPProtocol.Thm.Transport.Custody` for proofs of the following results.
`bypass_unchanged`, `loss_preserved`.

## up-spec References

* `up-l1/payload-paths/classic-coexistence-and-crossings.adoc`
  * `req~sdk-owned-frame-adapter~1`
  * `req~sdk-owned-frame-adapter-crossing-ownership-stated~1`
  * `req~sdk-owned-frame-adapter-loss-not-delivery~1`
* `up-l1/payload-paths/crossing-refusals-and-route-forms.adoc`
  * `req~sdk-owned-frame-adapter-native-refused~1`
-/

namespace UPProtocol.Transport.Adapter

/-- An adapter joins exactly one frame endpoint to Classic. -/
inductive Direction where
  /-- Classic to frame. -/
  | toFrame
  /-- Frame to Classic. -/
  | toClassic
  deriving DecidableEq

/-- A supported shape constrains kind, presence, encoding, route, direction and costs. -/
structure Offer where
  /-- Exact supported route. -/
  route : Route
  /-- Supported ownership transfer. -/
  direction : Direction
  /-- Permitted message kind. -/
  kind : UMessageType
  /-- Admitted encoding and presence. -/
  encoding : Option Nat
  /-- Maximum logical payload. -/
  maxBytes : Nat
  /-- Declared copy allowance. -/
  copies : Nat
  /-- Declared allocation allowance. -/
  allocations : Nat
  deriving DecidableEq

/-- An external observation never treats a partial handoff as delivery. -/
inductive Outcome where
  /-- Destination accepted the entire message. -/
  | delivered
  /-- Downstream refusal with original status and cause. -/
  | refused (code : UCode) (cause : String)
  /-- Transfer lost. -/
  | lost (cause : String)
  /-- Only the listed recipients received the transfer. -/
  | partialDelivery (recipients : List Nat) (cause : String)
  deriving DecidableEq

/-- Local failures identify the actual input or the conflicting declaration. -/
inductive Reason where
  /-- Invalid message. -/
  | invalid
  /-- No declared shape for this route and message. -/
  | unsupported (route : Nat) (kind : UMessageType) (encoding : Option Nat)
  /-- Native crossings are disallowed in either direction. -/
  | native (direction : Direction)
  /-- No copy budget. -/
  | undeclaredCopy
  /-- No allocation budget. -/
  | undeclaredAllocation
  /-- The input is no longer live. -/
  | ended
  deriving DecidableEq

/-- A detached copy has an independent lifetime and a fresh identity. -/
structure Ledger where
  /-- First unissued value identity. -/
  next : Nat := 0
  /-- Current origin direction and detached message per owner. -/
  live : List (Nat × (Direction × Message)) := []
  /-- Values whose lifetimes ended. -/
  ended : List Nat := []
  /-- Observed copies. -/
  copies : Nat := 0
  /-- Observed allocations. -/
  allocations : Nat := 0
  deriving DecidableEq

/-- Register the sole input owner at the origin end of the given direction. -/
def deposit (a : Ledger) (d : Direction) (m : Message) : Ledger :=
  { a with next := a.next + 1, live := (a.next,d,m) :: a.live }

/-- Explicit bypass leaves a Classic call independent of the frame configuration. -/
inductive Result where
  /-- Adapter was not selected. -/
  | bypass
  /-- Local refusal with the actual reasons. -/
  | refused (reasons : List Reason)
  /-- Preserved downstream result and any new owner. -/
  | downstream (outcome : Outcome) (newOwner : Option Nat)
  deriving DecidableEq

/-- Select by the actual message and route, without any conversion, decoding or re-encoding. -/
def supports (h : Handle) (d : Direction) (m : Message) (o : Offer) : Bool :=
  o.route == h.route && o.direction == d && o.kind == m.kind && o.encoding == m.encoding &&
    m.bytes.length ≤ o.maxBytes && h.route.accepts m

/-- This copy-only adapter reports every conflict, including simultaneous triggers. -/
def reasons (h : Handle) (d : Direction) (m : Message) (offers : List Offer) : List Reason :=
  let r := h.route
  let shape := offers.filter (supports h d m)
  let copies := shape.filter (·.copies ≥ 1)
  (if m.valid then [] else [.invalid]) ++
    (if r.wire == .serialized then [] else [.native d]) ++
    (if shape.isEmpty then [.unsupported r.number m.kind m.encoding]
     else if copies.isEmpty then [.undeclaredCopy]
     else if !copies.any (·.allocations ≥ 1) then [.undeclaredAllocation] else [])

/-- Local refusal preserves the input. After crossing, a failed downstream copy is ended
by this adapter, which has already consumed the input. -/
def cross (h : Handle) (a : Ledger) (id : Nat) (selected : Option (List Offer))
    (outcome : Outcome) : Result × Ledger :=
  match selected, a.live.lookup id with
  | none, _ => (.bypass,a)
  | some _, none => (.refused [.ended],a)
  | some offers, some (d,m) =>
    let failures := reasons h d m offers
    if !failures.isEmpty then (.refused failures,a)
    else
      let charged := { a with copies := a.copies + 1, allocations := a.allocations + 1 }
      let dest := if d == .toClassic then Direction.toFrame else .toClassic
      let copied := deposit charged dest { m with payload := m.payload.map (·.map idByte) }
      if outcome == .delivered then
        (.downstream outcome (some a.next),
          { copied with live := copied.live.filter (·.1 != id), ended := id :: a.ended })
      else
        (.downstream outcome none,
          { charged with next := a.next + 1, ended := a.next :: id :: a.ended
                         live := a.live.filter (·.1 != id) })
where
  idByte (b : UInt8) := b

end UPProtocol.Transport.Adapter
