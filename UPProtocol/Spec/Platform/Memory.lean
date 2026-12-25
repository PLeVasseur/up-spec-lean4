import UPProtocol.Spec.Platform.Arch
import UPProtocol.Spec.Transport.Routes
import UPProtocol.Spec.Transport.Iceoryx2

/-! # Backing identity, placement and access rights -/
namespace UPProtocol.Platform

/-- Exclusive construction and shared observation are distinct grants. -/
inductive Permission where
  /-- Exclusive writable reservation. -/
  | tx
  /-- Read-only pin. -/
  | rx
  deriving DecidableEq

/-- Offsets start at the canonical, line-aligned physical origin of the backing. -/
structure Region where
  /-- Canonical storage identity, independent of mapping. -/
  backing : Nat
  /-- Virtual mapping. -/
  mapping : Nat
  /-- Mapping incarnation. -/
  generation : Nat
  /-- Granted access. -/
  permission : Permission
  /-- Absolute byte offset in backing. -/
  offset : Nat
  /-- Mapped address. -/
  base : Nat
  /-- Whole grant including padding. -/
  bytes : Nat
  /-- Slot spacing. -/
  stride : Nat
  /-- Number of slots. -/
  slots : Nat
  /-- ABI alignment. -/
  alignment : Nat
  deriving DecidableEq

/-- A cleanup that writes still needs exclusive ownership. -/
abbrev ReaderMayWrite (r : Region) : Prop := r.permission = .tx

/-- Physical line separation, including the final byte of each nonempty range. -/
abbrev lineDisjoint (a b : Region) (line : Nat) : Prop :=
  0 < line ∧ (a.backing ≠ b.backing ∨ a.bytes = 0 ∨ b.bytes = 0 ∨
    (a.offset + a.bytes - 1) / line < b.offset / line ∨
    (b.offset + b.bytes - 1) / line < a.offset / line)

/-- Check the entire arena and both virtual and backing alignments. -/
def placed (t : TargetParams) (r : Region) (extent granule grant : Nat) : Bool :=
  fitsObject t r.base r.bytes && isPow2 granule && isPow2 r.alignment &&
    decide (0 < r.slots ∧ 0 < extent ∧ extent ≤ r.stride ∧ r.slots * r.stride ≤ r.bytes ∧
      r.alignment ≤ min t.alignmentMax (min grant t.routeAlignMax) ∧
      r.base % r.alignment = 0 ∧ r.stride % r.alignment = 0 ∧
      r.offset % granule = 0 ∧ r.base % granule = 0 ∧ r.stride % granule = 0)

/-- Observations of the backing held by the owner of a single loan. -/
structure LeaseFacts where
  /-- Backing of the observed region. -/
  backing : Nat
  /-- Grant whose origin defines the initialized prefix. -/
  mapping : Nat
  /-- Current incarnation of the grant. -/
  generation : Nat
  /-- Slot to which the pin belongs. -/
  slot : Nat
  /-- Contiguous initialized prefix measured from the region origin. -/
  initialized : Nat
  /-- Mapping is still present. -/
  live : Bool
  /-- Outstanding pins. -/
  readers : Nat
  /-- Writers with access to this image. -/
  writers : Nat
  /-- Foreign calls not yet joined. -/
  callbacks : Nat
  /-- Outstanding device grants. -/
  devices : Nat
  /-- Confirmed return to the owner. -/
  returned : Bool
  deriving DecidableEq

/-- For snapshots the observed region is the private image after coherent acquisition. -/
def stableView (r : Region) (l : LeaseFacts) (slot n : Nat) : Bool :=
  decide (l.backing = r.backing ∧ l.mapping = r.mapping ∧ l.generation = r.generation ∧
    l.slot = slot ∧ slot < r.slots ∧ 0 < n ∧ n ≤ r.stride ∧
    slot * r.stride + n ≤ l.initialized ∧ l.initialized ≤ r.bytes ∧
    r.permission = .rx ∧ l.live = true ∧ l.returned = false ∧
    0 < l.readers ∧ l.writers = 0 ∧ l.devices = 0)

/-- A returned token alone cannot release physical custody. -/
def reclaimable (l : LeaseFacts) : Bool :=
  l.returned && decide (l.readers = 0 ∧ l.writers = 0 ∧ l.callbacks = 0 ∧ l.devices = 0)

/-- Zero denotes an unpublished image. Require one atomic read window across every region. -/
def stableSnapshot (before after : Nat) (secondary : List (Nat × Nat)) : Bool :=
  before != 0 && before == after && before % 2 == 0 && before < 2 ^ 32 - 2 &&
    secondary.all (fun p => p.1 == before && p.2 == after)

/-- Canonical adapter to the existing native header. -/
def toIceOrder : Endian → Transport.Iceoryx2.Endian
  | .littleEndian => .littleEndian
  | .bigEndian => .bigEndian

/-- Recover host order from an existing endpoint. -/
def fromIceOrder : Transport.Iceoryx2.Endian → Endian
  | .littleEndian => .littleEndian
  | .bigEndian => .bigEndian

/-- Recompute signed ceilings and intersect every narrower receiver grant. -/
def iceLimits (t : TargetParams) (g : Transport.Iceoryx2.Limits) :
    Transport.Iceoryx2.Limits :=
  let m := min t.addressMax g.addressMax
  { metadata := g.metadata, payload := g.payload, alignment := g.alignment
    addressMax := m, signedDisplacements := true, objectMax := min g.objectMax (m / 2)
    alignmentMax := min g.alignmentMax (min t.routeAlignMax ((m + 1) / 2))
    order := toIceOrder t.endian, enclosingMax := g.enclosingMax
    metadataRequired := g.metadataRequired }

/-- Apply the complete header check before demanding the canonical gap and zero fill. -/
def canonicalFrame (t : TargetParams) (g : Transport.Iceoryx2.Limits)
    (f : Transport.Iceoryx2.Frame) : Bool :=
  let limits := iceLimits t g
  if (Transport.Iceoryx2.checkedCheck limits f).isSome then false
  else if ¬ (0 < f.base ∧ f.base ≤ limits.addressMax ∧
      0 < f.headerBase ∧ f.headerBase + 40 ≤ limits.addressMax + 1 ∧
      (f.headerBase + 40 ≤ f.base ∨ f.base + f.region.length ≤ f.headerBase) ∧
      f.region.length ≤ limits.objectMax ∧
      f.base + f.region.length ≤ limits.addressMax + 1) then false
  else
    let h := Transport.Iceoryx2.layout limits.order f.headerBytes
    let m := h.metadata.toNat
    let gap := h.offset.toNat - m
    h.alignment.toNat == g.alignment && gap < g.alignment &&
      ((f.region.drop m).take gap).all (· == 0) &&
      (f.region.drop (h.offset.toNat + h.payload.toNat)).all (· == 0)

end UPProtocol.Platform
