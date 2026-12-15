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
  /-- Live frame owner belongs to a different route than the supplied crossing handle. -/
  | routeMismatch (actual : Option Nat) (requested : Nat)
  /-- No copy budget. -/
  | undeclaredCopy
  /-- No allocation budget. -/
  | undeclaredAllocation
  /-- The input is no longer live. -/
  | ended
  deriving DecidableEq

/-- Checked origin side of a deposited value: Classic carries no route, whereas a frame-side
value binds its admitted route handle (`req~sdk-owned-frame-adapter-crossing-routes-stated~1`). -/
inductive Source where
  /-- Value lives on the Classic side and may cross to a frame route. -/
  | classic
  /-- Value lives on the frame side of the admitted handle's route and may cross to Classic. -/
  | frame (handle : Handle)

/-- One live adapter-tracked value: its crossing direction, bound frame route (`some r` for a
frame-side owner, `none` for Classic), and detached message. -/
structure Entry where
  /-- Next permitted crossing direction. -/
  direction : Direction
  /-- Checked route that owns this value on the frame side (`none` on Classic). -/
  route : Option Route
  /-- Detached message value. -/
  message : Message
  deriving DecidableEq

/-- A detached copy has an independent lifetime and a fresh identity. -/
structure Ledger where
  /-- First unissued value identity. -/
  next : Nat := 0
  /-- Current origin direction, bound frame route and detached message per owner. -/
  live : List (Nat × Entry) := []
  /-- Values whose lifetimes ended. -/
  ended : List Nat := []
  /-- Observed copies. -/
  copies : Nat := 0
  /-- Observed allocations. -/
  allocations : Nat := 0
  deriving DecidableEq

/-- Register the sole input owner at its checked origin side. -/
def deposit (a : Ledger) (src : Source) (m : Message) : Ledger :=
  let entry : Entry := match src with
    | .classic => ⟨.toFrame, none, m⟩
    | .frame h => ⟨.toClassic, some h.route, m⟩
  { a with next := a.next + 1, live := (a.next, entry) :: a.live }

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

/-- Local crossing refusal diagnostics (`def~sdk-owned-frame-adapter-refusal-reason-rule~1`):
reports `.invalid` for an invalid message, `.native d` for a non-serialized route, and the first
failing offer stage among `.unsupported` (no matching offer shape), `.undeclaredCopy` (no matching
offer declares a copy), or `.undeclaredAllocation` (no copy-capable offer declares an allocation).
Naming at least one actual trigger satisfies the rule even when copy and allocation both fail. -/
def reasons (h : Handle) (d : Direction) (m : Message) (offers : List Offer) : List Reason :=
  let r := h.route
  let shape := offers.filter (supports h d m)
  let copies := shape.filter (·.copies ≥ 1)
  (if m.valid then [] else [.invalid]) ++
    (if r.wire == .serialized then [] else [.native d]) ++
    (if shape.isEmpty then [.unsupported r.number m.kind m.encoding]
     else if copies.isEmpty then [.undeclaredCopy]
     else if !copies.any (·.allocations ≥ 1) then [.undeclaredAllocation] else [])

/-- Local refusal preserves the input (`req~sdk-owned-frame-adapter-refused-stays~1`). For a
frame-side owner (`.toClassic`), the crossing handle must match the owner's bound route before
matching offers or charging copies. After crossing, a failed downstream copy is ended by this
adapter, which has already consumed the input. -/
def cross (h : Handle) (a : Ledger) (id : Nat) (selected : Option (List Offer))
    (outcome : Outcome) : Result × Ledger :=
  match selected, a.live.lookup id with
  | none, _ => (.bypass, a)
  | some _, none => (.refused [.ended], a)
  | some offers, some ⟨d, bound, m⟩ =>
    if d == .toClassic && bound != some h.route then
      (.refused [.routeMismatch (bound.map Route.number) h.route.number], a)
    else
      let failures := reasons h d m offers
      if !failures.isEmpty then (.refused failures, a)
      else
        let charged := { a with copies := a.copies + 1, allocations := a.allocations + 1 }
        let dest : Source := if d == .toClassic then .classic else .frame h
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
