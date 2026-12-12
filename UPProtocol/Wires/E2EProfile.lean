import Std
import UPProtocol.Prelude

/-!
# Profile 1 — transmitted octets, CRC-64/XZ and sender checks

* up-l1/wires/e2e-profile-v1/common-header-and-crc.adoc
  (oft-sid req~wire-e2e-common-profile-v1~1, req~wire-e2e-common-crc-parameters~1,
  req~wire-e2e-common-crc-stored-big-endian~1, req~wire-e2e-common-crc-scope~1,
  req~wire-e2e-common-serialized-coverage~1, req~wire-e2e-common-corrupt-response-tuples~1).
* up-l1/wires/e2e/frame-checks-and-refusals.adoc (req~wire-e2e-length-crc-corrupt~1,
  req~wire-e2e-corrupt-first~1, req~wire-e2e-undeclared-before-mismatch~1,
  req~wire-e2e-identity-mismatch-refused~1).
* up-l1/wires/e2e-profile-v1/data-id-derivation.adoc (req~wire-e2e-data-id-profile-v1~1)
  and up-l1/wires/e2e-profile-v1/sender-membership.adoc
  (req~wire-e2e-data-id-membership-exact~1).

The model is byte-oriented. BE and LE denote big and little endian respectively.
-/

namespace UPProtocol.Wires

/-- One octet, with exactly eight significant bits. -/
abbrev Octet := BitVec 8

/-- Bytes in physical order, starting at offset zero. -/
abbrev Bytes := List Octet

/-- Fixed-width little-endian digits. Transmitters check range before use. -/
def writeLE : Nat → Nat → Bytes
  | 0, _ => []
  | w + 1, n => BitVec.ofNat 8 n :: writeLE w (n / 256)

/-- Recover the unsigned value of little-endian digits using unbounded arithmetic. -/
def readLE : Bytes → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * readLE bs

/-- Fixed-width big-endian digits. -/
def writeBE (w n : Nat) : Bytes := (writeLE w n).reverse

/-- Interpret a big-endian slice of bytes. -/
def readBE (bs : Bytes) : Nat := readLE bs.reverse

/-- The width parameter determines the byte count even for zero. -/
@[simp] theorem length_writeLE (w n : Nat) : (writeLE w n).length = w := by
  induction w generalizing n <;> simp_all [writeLE]

/-- Every in-range unsigned word survives a little-endian round trip. -/
theorem read_writeLE (w n : Nat) (fits : n < 256 ^ w) : readLE (writeLE w n) = n := by
  induction w generalizing n with
  | zero => simp at fits; simp [writeLE, readLE, fits]
  | succ w ih =>
    rw [Nat.pow_succ, Nat.mul_comm] at fits
    simp only [writeLE, readLE, ih _ (Nat.div_lt_of_lt_mul fits), BitVec.toNat_ofNat]
    exact Nat.mod_add_div n 256

/-- Big-endian storage preserves the full value when the width check succeeds. -/
theorem read_writeBE (w n : Nat) (fits : n < 256 ^ w) : readBE (writeBE w n) = n := by
  simpa [readBE, writeBE] using read_writeLE w n fits

namespace E2E

/-- Reflected CRC bit step. The feedback polynomial has its top bit set. -/
def bitStep (r : BitVec 64) : BitVec 64 :=
  (r >>> 1) ^^^ (if r.getLsbD 0 then 0xc96c5795d7870f42 else 0)

/-- Iterate the reflected recurrence without appending any zero octets. -/
def steps : Nat → BitVec 64 → BitVec 64
  | 0, r => r
  | n + 1, r => steps n (bitStep r)

/-- Mix a byte into the low register bits and advance eight times. -/
def feed (r : BitVec 64) (b : Octet) : BitVec 64 := steps 8 (r ^^^ b.setWidth 64)

/-- CRC-64/XZ with all-ones initialization and final complement. -/
def crc (bs : Bytes) : BitVec 64 :=
  bs.foldl feed 0xffffffffffffffff ^^^ 0xffffffffffffffff

/-- The result's high bit recovers the old low bit. The shift retains the rest. -/
theorem bitStep_injective : Function.Injective bitStep := by
  intro x y h
  have recover (r : BitVec 64) : (bitStep r).getLsbD 63 = r.getLsbD 0 := by
    rw [bitStep, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_of_ge r (1 + 63) (show 64 ≤ 1 + 63 by decide)]
    cases r.getLsbD 0 <;> decide
  have low : x.getLsbD 0 = y.getLsbD 0 := by rw [← recover, ← recover y, h]
  unfold bitStep at h
  rw [low, BitVec.xor_left_inj] at h
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  cases i with
  | zero => exact low
  | succ j =>
    simpa only [BitVec.getLsbD_ushiftRight, Nat.add_comm 1 j] using
      congrArg (fun z : BitVec 64 => z.getLsbD j) h

/-- Iterating the invertible shift preserves distinct registers. -/
theorem steps_injective (n : Nat) : Function.Injective (steps n) := by
  induction n with
  | zero => exact fun _ _ h => h
  | succ _ ih => exact fun _ _ h => bitStep_injective (ih h)

/-- A common suffix cannot merge two CRC register states. -/
theorem suffix_injective (bs : Bytes) : Function.Injective (fun r => bs.foldl feed r) := by
  induction bs with
  | nil => exact fun _ _ h => h
  | cons b _ ih =>
    intro x y h
    exact (BitVec.xor_left_inj _).mp (steps_injective 8 (ih h))

/-- Changing exactly one covered byte changes the CRC, for any prefix and suffix. -/
theorem single_byte_detected (before after : Bytes) {a b : Octet} (diff : a ≠ b) :
    crc (before ++ a :: after) ≠ crc (before ++ b :: after) := by
  intro h
  simp only [crc, BitVec.xor_left_inj, List.foldl_append, List.foldl_cons] at h
  have mixed := steps_injective 8 (suffix_injective after h)
  have same := (BitVec.xor_right_inj _).mp mixed
  apply diff
  simpa only [BitVec.setWidth_setWidth_of_le _ (show 8 ≤ 64 by decide), BitVec.setWidth_eq]
    using congrArg (BitVec.setWidth 8) same

#guard crc [49,50,51,52,53,54,55,56,57] == 0x995dc9bbdf1939fa
#guard crc [0,0,0,0] == 0xf4a586351e1b9f4b
#guard crc [0xf2,1,0x83] == 0x319c27668164f1c6
#guard crc [0xf2,1,0x82] != 0x319c27668164f1c6

-- SPEC-GAP [L03-GAP-01]: select v1 by route. The magic/version prefix belongs to
-- the Data-ID hash input. There is no space for it in the transmitted header.
/-- Exact domain separator at the start of the canonical Data-ID derivation tuple. -/
def derivationTag : Bytes :=
  [0x55,0x50,0x2d,0x45,0x32,0x45,0x2d,0x44,0x41,0x54,0x41,0x2d,0x49,0x44,0,1]

/-- Route-selected interpretation. Publish and Notification share the topic header. -/
inductive Kind where
  | topic | request | response
  deriving DecidableEq, Repr

/-- Header length H includes the eight stored CRC octets. -/
def headerSize : Kind → Nat
  | .topic => 32
  | .request | .response => 48

/-- The five uncompleted source fields compared before locality substitution. -/
structure Source where
  authority : String
  typeId : Nat
  instanceId : Nat
  major : Nat
  resource : Nat
  deriving DecidableEq, Repr

/-- A canonical authority and checked unsigned UUri fields, after validation and locality
substitution by the Language Library. No display URI or protocol-buffer bytes are hashed. -/
def uriBytes (u : Source) : Option Bytes :=
  let name := u.authority.toUTF8.data.toList.map UInt8.toBitVec
  if name.length ≤ 128 ∧ name.all (fun b => decide (b.toNat < 128)) ∧
      u.typeId < 0xffff ∧ 1 ≤ u.instanceId ∧ u.instanceId < 0xffff ∧
      u.major < 0xff ∧ u.resource < 0xffff then
    some (writeBE 1 name.length ++ name ++ writeBE 2 u.typeId ++ writeBE 2 u.instanceId ++
      writeBE 1 u.major ++ writeBE 2 u.resource)
  else none

/-- Only applicable fixed sinks participate. Derivation checks resource domains
individually. Deployment tuple coherence is a separate setup check. -/
def resourceDomain (kind : UMessageType) (src route : Nat) (sink : Option Source) : Bool :=
  let topic := fun n => decide (0x8000 ≤ n ∧ n < 0xffff)
  let method := fun n => decide (1 ≤ n ∧ n ≤ 0x7fff)
  match kind, sink with
  | .publish, none => topic src && topic route
  | .notification, some dest => topic src && topic route && decide (dest.resource = 0)
  | .request, some dest => decide (src = 0) && method route && method dest.resource
  | .response, none => method src && method route
  | _, _ => false

/-- Versioned input to SHA-256, using canonicalized addresses supplied by the caller. -/
def canonicalTuple (kind : UMessageType) (src : Source) (route : Nat)
    (sink : Option Source) : Option Bytes := do
  guard (resourceDomain kind src.resource route sink)
  let tag : Octet := match kind with
    | .publish => 1
    | .request => 2
    | .response => 3
    | .notification => 4
    | .unspecified => 0
  let sender ← uriBytes src
  let tail ← match sink with
    | none => some [0]
    | some dest => (uriBytes dest).map (1 :: ·)
  return derivationTag ++ [tag] ++ sender ++ writeBE 2 route ++ tail

/-- Network-order first four bytes of the externally supplied SHA-256 digest. -/
def idPrefix (digest : BitVec 256) : Nat := (digest >>> 224).toNat

/-- Deployment and admitted metadata supply sender membership and numerical IDs separately.
The Language Library supplies the expected SHA-256 prefix for the admitted tuple. -/
structure Binding where
  rawSource : Source
  declaredSources : List Source
  rawFixedSink : Option Source
  expected : Nat
  declaredIDs : List Nat
  deriving Repr

/-- Compare exact raw fields when membership is required, before testing the header. -/
def member (b : Binding) : Bool :=
  let required := b.rawSource.authority.isEmpty || b.rawFixedSink.any (fun s => s.authority.isEmpty)
  !required || decide (b.rawSource ∈ b.declaredSources)

/-- Even an exact hash collision cannot grant membership to an undeclared empty source. -/
theorem empty_source_refused (b : Binding) (empty : b.rawSource.authority.isEmpty = true)
    (missing : b.rawSource ∉ b.declaredSources) : member b = false := by
  simp [member, empty, missing]

/-- Decode one BE header field. Only used after length admission for successful reads. -/
def field (frame : Bytes) (offset width : Nat) : Nat :=
  readBE ((frame.drop offset).take width)

/-- Request counter and lexicographically ordered 80-bit incarnation, also echoed on replies. -/
structure Stamp where
  counter : Nat
  incarnation : Nat
  deriving DecidableEq, Repr

/-- Offsets 14–23 concatenate Start and Entropy in network order. -/
def stamp (f : Bytes) : Stamp := ⟨field f 8 6, field f 14 10⟩

/-- A response binds the request's sender and stamp and matches the outer status. -/
structure Call where
  clientID : Nat
  sent : Stamp
  commstatus : UCode
  deriving Repr

/-- RPC client echo check after common header verification. -/
def echoes (call : Call) (f : Bytes) : Bool :=
  decide (field f 24 4 = call.clientID ∧ stamp f = call.sent ∧
    field f 30 2 = call.commstatus.toNat)

/-- The four legal result, status and refusal-kind rows. -/
def responseTuple (result status refusal : Nat) : Bool :=
  match result with
  | 0 => decide (status = 0 ∧ refusal = 0)
  | 1 => decide (1 ≤ status ∧ status ≤ 16 ∧ refusal = 0)
  | 2 | 3 => decide (status = 10 ∧ 1 ≤ refusal ∧ refusal ≤ 7)
  | _ => false

/-- Method fields include all seven reserved bytes. Topics have no method fields. -/
def methodOK (kind : Kind) (f : Bytes) : Bool :=
  match kind with
  | .topic => true
  | .request => decide (field f 24 4 = field f 0 4 ∧ field f 28 1 = 2 ∧ field f 29 11 = 0)
  | .response => decide (field f 28 1 = 3 ∧ field f 33 7 = 0) &&
      responseTuple (field f 29 1) (field f 30 2) (field f 32 1)

/-- A typed topic/request header. Fixed widths prevent truncation of the sending fields. -/
structure Origin where
  dataID : BitVec 32
  counter : BitVec 48
  start : BitVec 48
  entropy : BitVec 32

/-- Common bytes [0,24). Length denotes the entire outer payload. -/
def common (o : Origin) (extent : BitVec 32) : Bytes :=
  writeBE 4 o.dataID.toNat ++ writeBE 4 extent.toNat ++ writeBE 6 o.counter.toNat ++
    writeBE 6 o.start.toNat ++ writeBE 4 o.entropy.toNat

/-- A request adds its own Data ID, type 2, and eleven zero octets. -/
def originHeader (o : Origin) (extent : BitVec 32) (rpc : Bool) : Bytes :=
  common o extent ++
    if rpc then writeBE 4 o.dataID.toNat ++ [2] ++ List.replicate 11 0 else []

/-- The CRC starts at offset 24 on topics and 40 on requests for all field values. -/
theorem crc_offset (o : Origin) (p : BitVec 32) (rpc : Bool) :
    (originHeader o p rpc).length + 8 = headerSize (if rpc then .request else .topic) := by
  cases rpc <;> simp [originHeader, common, writeBE, headerSize]

/-- Produce a contiguous serialized topic/request envelope when P fits four octets. -/
def sealFrame (o : Origin) (rpc : Bool) (body : Bytes) : Option Bytes :=
  let p := (if rpc then 48 else 32) + body.length
  if p < 256 ^ 4 then
    let front := originHeader o (BitVec.ofNat 32 p) rpc
    some (front ++ writeBE 8 (crc (front ++ body)).toNat ++ body)
  else none

/-- Logical CRC input. Composition selects the covered portion of bytes after H. -/
def covered (kind : Kind) (inner : Bytes → Bytes) (f : Bytes) : Bytes :=
  f.take (headerSize kind - 8) ++ inner (f.drop (headerSize kind))

/-- Numerical CRC field from the last eight header octets. -/
def stored (kind : Kind) (f : Bytes) : Nat := field f (headerSize kind - 8) 8

/-- Early E2E faults in wire precedence order, after external membership admission. -/
inductive Fault where
  | corrupt | undeclaredID | identityMismatch
  deriving DecidableEq, Repr

/-- Common verification. Native frame geometry is checked independently before this point. -/
def verify (kind : Kind) (b : Binding) (inner : Bytes → Bytes) (f : Bytes) : Option Fault :=
  if f.length < headerSize kind then some .corrupt
  else if field f 4 4 ≠ f.length then some .corrupt
  else if !methodOK kind f then some .corrupt
  else if (crc (covered kind inner f)).toNat ≠ stored kind f then some .corrupt
  else if field f 0 4 ∉ b.declaredIDs then some .undeclaredID
  else if field f 0 4 ≠ b.expected then some .identityMismatch
  else none

/-- Length, method and CRC checks together describe corruption independently of any ID. -/
def Intact (kind : Kind) (inner : Bytes → Bytes) (f : Bytes) : Prop :=
  headerSize kind ≤ f.length ∧ field f 4 4 = f.length ∧ methodOK kind f = true ∧
    (crc (covered kind inner f)).toNat = stored kind f

/-- All framing and CRC failures outrank both possible numerical identity errors. -/
theorem corruption_first (k : Kind) (b : Binding) (inner : Bytes → Bytes) (f : Bytes) :
    verify k b inner f = some .corrupt ↔ ¬ Intact k inner f := by
  unfold verify Intact
  split
  · rename_i short
    simp [Nat.not_le.mpr short]
  split
  · simp_all
  split
  · simp_all
  split
  · simp_all
  split
  · simp_all
  split <;> simp_all

/-- An intact but undeclared numerical ID wins over mismatching expected identity. -/
theorem undeclared_first (k : Kind) (b : Binding) (inner : Bytes → Bytes) (f : Bytes)
    (good : Intact k inner f) (missing : field f 0 4 ∉ b.declaredIDs) :
    verify k b inner f = some .undeclaredID := by
  obtain ⟨size, lengthOK, method, checksum⟩ := good
  simp [verify, Nat.not_lt.mpr size, lengthOK, method, checksum, missing]

/-- A verified frame satisfies framing, CRC comparison, declaration and exact ID equality. -/
theorem verification_sound (k : Kind) (b : Binding) (inner : Bytes → Bytes) (f : Bytes)
    (ok : verify k b inner f = none) :
    headerSize k ≤ f.length ∧ field f 4 4 = f.length ∧ methodOK k f = true ∧
    (crc (covered k inner f)).toNat = stored k f ∧
    field f 0 4 ∈ b.declaredIDs ∧ field f 0 4 = b.expected := by
  unfold verify at ok
  split at ok <;> simp_all
  repeat first | split at ok <;> simp_all | assumption

/-- Even a recomputed CRC cannot make the wrong numerical Data ID pass. -/
theorem wrong_id_refused (k : Kind) (b : Binding) (inner : Bytes → Bytes) (f : Bytes)
    (wrong : field f 0 4 ≠ b.expected) : verify k b inner f ≠ none :=
  fun ok => wrong (verification_sound k b inner f ok).2.2.2.2.2

/-- A one-byte substitution in the logical input fails with the original CRC.
This claim intentionally excludes native padding and multi-byte changes. -/
theorem corrupted_frame_refused (k : Kind) (b : Binding) (inner : Bytes → Bytes)
    (f before after : Bytes) {a z : Octet} (diff : a ≠ z)
    (was : stored k f = (crc (before ++ a :: after)).toNat)
    (now : covered k inner f = before ++ z :: after) : verify k b inner f ≠ none := by
  intro ok
  have eq := (verification_sound k b inner f ok).2.2.2.1
  rw [was, now] at eq
  exact single_byte_detected before after diff (BitVec.eq_of_toNat_eq eq.symm)

/-- Single published common serialized Publish vector CS01. -/
private def cs01 : Bytes :=
  [0x75,0xb1,0x3a,0xe9,0,0,0,39,0,1,2,3,4,5,1,2,3,4,5,6,7,8,9,10,
   0x2d,0x92,1,0xa6,0x61,0x5b,0x93,0xc0,8,1,18,3,97,98,99]

private def source : Source := ⟨"",1,1,1,0x8000⟩
private def binding : Binding := ⟨source, [source], none, 0x75b13ae9, [0x75b13ae9]⟩

#guard sealFrame ⟨0x75b13ae9,0x000102030405,0x010203040506,0x0708090a⟩ false
  [8,1,18,3,97,98,99] == some cs01
#guard stamp cs01 == ⟨0x000102030405,0x0102030405060708090a⟩
#guard verify .topic binding id cs01 == none
#guard verify .topic binding id (cs01.set 38 100) == some .corrupt
#guard verify .topic binding id (cs01.set 7 40) == some .corrupt
#guard verify .topic {binding with declaredIDs := []} id cs01 == some .undeclaredID
#guard verify .topic {binding with expected := 0} id cs01 == some .identityMismatch
#guard verify .topic {binding with declaredIDs := []} id [] == some .corrupt
#guard member binding
#guard !member {binding with declaredSources := [{source with authority := "alias"}]}
#guard responseTuple 1 10 0 && responseTuple 3 10 7 && !responseTuple 2 10 0

-- ID01. Check the hash preimage and the digest projection independently.
private def publisher : Source := ⟨"publisher.example",0x1234,1,1,0x8001⟩
#guard canonicalTuple .publish publisher 0x8001 none ==
  some (writeBE 45 0x55502d4532452d444154412d4944000101117075626c69736865722e6578616d706c6512340001018001800100)
#guard idPrefix 0x75b13ae921eff1b36259829a269773278dc1701ed4d9261cad1354957f57e013 == binding.expected
#guard (canonicalTuple .publish publisher 7 none).isNone
#guard (canonicalTuple .request {publisher with resource := 0} 7 none).isNone
#guard !member {binding with rawSource := publisher, rawFixedSink := some source}

end E2E
end UPProtocol.Wires
