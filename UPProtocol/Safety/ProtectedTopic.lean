import UPProtocol.Safety.PendingCleanup

/-!
# Serialized, single-sender Publish channel in one continuous reference incarnation

* up-l1/wires/e2e-profile-v1/common-header-and-crc.adoc — req~wire-e2e-common-profile-v1~1,
  req~wire-e2e-common-crc-parameters~1, req~wire-e2e-common-serialized-coverage~1,
  req~wire-e2e-common-crc-compare~1
* up-l1/wires/e2e/frame-checks-and-refusals.adoc — req~wire-e2e-length-crc-corrupt~1,
  req~wire-e2e-identity-mismatch-refused~1, req~wire-e2e-first-frame-delivered~1
* up-l1/wires/e2e/replay-window.adoc — req~wire-e2e-window-judges-frame~1,
  req~wire-e2e-window-repeat-refused~1, req~wire-e2e-window-late-topic-refused~1
* safety/elements/up-rust/assumptions-of-use/e2e-threading-residuals-and-counters.adoc —
  aou~seooc-e2e-no-authentication-accepted~1, aou~seooc-e2e-undetectable-faults-accepted~1,
  aou~seooc-e2e-residuals-accepted~1
* safety/elements/up-rust/assumptions-of-use/transport-access-and-qualified-parts.adoc —
  aou~seooc-peer-access~1

The caller supplies the derived source Data-ID and the numerical stored CRC after
big-endian decoding. The trusted ingress designation is independent of those fields.
Only the topic delivery decision is projected from the window. Late request delivery,
loss accounting, and adoption across restarts require different state.
-/

namespace UPProtocol.Safety.ProtectedTopic

open PendingCleanup

/-- Read-only channel provenance supplied by the deployment, never by the message. -/
inductive Port where
  | dedicated | qm | otherPeer
  deriving DecidableEq

/-- Header counters and start values are unsigned 48-bit integers with no wrap. -/
abbrev Counter := Fin (2^48)

/-- The common protected header fields followed by the serialized inner payload. -/
structure Body where
  dataId : UInt32
  extent : UInt32
  counter : Counter
  start : Counter
  entropy : UInt32
  payload : Payload
  deriving DecidableEq

/-- Numerical CRC and derived source identifier are separate from protected bytes. -/
structure Frame where
  body : Body
  stored : UInt64
  sourceId : UInt32
  deriving DecidableEq

/-- Fixed-width network byte order for an already width-checked integer. -/
def bigEndian (width value : Nat) : List UInt8 :=
  (List.range width).reverse.map fun i => UInt8.ofNat (value >>> (8 * i))

/-- Topic header octets 0..23 and all inner bytes. The stored CRC is skipped. -/
def covered (b : Body) : List UInt8 :=
  bigEndian 4 b.dataId.toNat ++ bigEndian 4 b.extent.toNat ++
  bigEndian 6 b.counter.val ++ bigEndian 6 b.start.val ++ bigEndian 4 b.entropy.toNat ++ b.payload

/-- One reflected CRC-64/XZ step with the Profile 1 polynomial. -/
def crcBit (r : UInt64) : UInt64 :=
  if r &&& 1 == 1 then (r >>> 1) ^^^ 0xC96C5795D7870F42 else r >>> 1

/-- Process the low octet in precisely eight steps. -/
def crcByte (r : UInt64) (b : UInt8) : UInt64 :=
  Nat.repeat crcBit 8 (r ^^^ b.toUInt64)

/-- The all-ones initial register and final XOR are applied once per frame. -/
def crc (bytes : List UInt8) : UInt64 :=
  bytes.foldl crcByte 0xFFFFFFFFFFFFFFFF ^^^ 0xFFFFFFFFFFFFFFFF

/-- A setup-bound sender, reference incarnation and maximum serialized payload. -/
structure Channel where
  sender : UInt32
  start : Counter
  entropy : UInt32
  maxBytes : Nat
  deriving DecidableEq

/-- The highest delivered topic counter. None means a fresh, empty reference. -/
abbrev History := Option Counter

/-- Topic delivery excludes repeats, clear late bits, out-of-window and below-floor frames. -/
def fresh (history : History) (c : Counter) : Bool :=
  match history with
  | none => true
  | some high => decide (high < c)

-- SPEC-GAP [L05-GAP-04]: Require a dedicated port and exclude CRC collisions or coherent wrong data.
-- SPEC-GAP [L05-GAP-05]: Pin one incarnation and retain its high-water mark across the trace.
/-- The outer deployment gate distinguishes physical access, bounds and reference continuity. -/
inductive Verdict where
  | excluded | oversized | corrupt | undeclared | mismatch | wrongEpoch | stale | accepted
  deriving DecidableEq

/-- Bound the input before CRC work. The E2E checks precede counter judgment. -/
def judge (channel : Channel) (history : History) (port : Port) (f : Frame) : Verdict :=
  if port ≠ .dedicated then .excluded
  else if f.body.payload.length > channel.maxBytes then .oversized
  else if f.body.extent.toNat ≠ 32 + f.body.payload.length ∨
          f.stored ≠ crc (covered f.body) then .corrupt
  else if f.body.dataId ≠ channel.sender then .undeclared
  else if f.body.dataId ≠ f.sourceId then .mismatch
  else if f.body.start ≠ channel.start ∨ f.body.entropy ≠ channel.entropy then .wrongEpoch
  else if fresh history f.body.counter then .accepted else .stale

/-- Necessary delivery checks, independently of the assumed fault model. -/
structure Checked (c : Channel) (h : History) (p : Port) (f : Frame) : Prop where
  dedicated : p = .dedicated
  size : f.body.payload.length ≤ c.maxBytes
  extent : f.body.extent.toNat = 32 + f.body.payload.length
  checksum : f.stored = crc (covered f.body)
  sender : f.body.dataId = c.sender
  source : f.body.dataId = f.sourceId
  start : f.body.start = c.start
  entropy : f.body.entropy = c.entropy
  newer : fresh h f.body.counter = true

/-- Wire acceptance enforces every check before the first consumer access. -/
theorem accepted_checks (c : Channel) (h : History) (p : Port) (f : Frame)
    (ok : judge c h p f = .accepted) : Checked c h p f := by
  unfold judge at ok
  repeat split at ok <;> try contradiction
  constructor <;> grind

/-- Any input on an excluded port is rejected, even with perfectly consistent metadata. -/
theorem outside_port (c : Channel) (h : History) (p : Port) (f : Frame)
    (wrong : p ≠ .dedicated) : judge c h p f = .excluded := by
  simp [judge, wrong]

/-- A failed numerical CRC can never reach a consumer. -/
theorem corrupt_rejected (c : Channel) (h : History) (p : Port) (f : Frame)
    (bad : f.stored ≠ crc (covered f.body)) : judge c h p f ≠ .accepted := by
  intro ok
  exact bad (accepted_checks c h p f ok).checksum

/-- Independent fault assumptions for a sent value. Neither compares with the verdict.
An outsider has arbitrary bytes. A dedicated sender can incur a tag-only fault or
a body fault preserving the original tag and changing the CRC syndrome. -/
def CoveredFault (original : Body) (p : Port) (f : Frame) : Prop :=
  p ≠ .dedicated ∨ f.body = original ∨
    (f.stored = crc (covered original) ∧ crc (covered f.body) ≠ crc (covered original))

/-- Under the stated fault coverage, accepted protected bytes are exactly the sent bytes. -/
theorem integrity (c : Channel) (h : History) (p : Port) (f : Frame) (original : Body)
    (fault : CoveredFault original p f) (ok : judge c h p f = .accepted) :
    f.body = original := by
  have checks := accepted_checks c h p f ok
  rcases fault with outside | same | ⟨tag, changed⟩
  · exact (outside checks.dedicated).elim
  · exact same
  · exact (changed (checks.checksum.symm.trans tag)).elim

/-- Only wire acceptance advances this projection. The application cannot roll it back. -/
def advance (c : Channel) (h : History) (p : Port) (f : Frame) : History :=
  if judge c h p f = .accepted then some f.body.counter else h

/-- Process arbitrary intervening frames in serialized decode order. -/
def observe (c : Channel) (h : History) (traffic : List (Port × Frame)) : History :=
  traffic.foldl (fun high input => advance c high input.1 input.2) h

/-- Once a counter is covered, subsequent traffic cannot reopen it for topic delivery. -/
theorem remains_stale (c : Channel) (h : History) (traffic : List (Port × Frame))
    (seen : Counter) (was : fresh h seen = false) :
    fresh (observe c h traffic) seen = false := by
  induction traffic generalizing h with
  | nil => exact was
  | cons input rest ih =>
    change fresh (observe c (advance c h input.1 input.2) rest) seen = false
    apply ih
    unfold advance
    split
    next ok =>
      have newer := (accepted_checks _ _ _ _ ok).newer
      cases choice : h with
      | none => simp [choice, fresh] at was
      | some old =>
        simp [choice, fresh] at was newer ⊢
        exact Nat.le_trans (show seen.val ≤ old.val from was) (Nat.le_of_lt newer)
    next => exact was

/-- Replaying a delivered counter after any intervening traffic never delivers it again. -/
theorem replay_rejected (c : Channel) (h : History) (p : Port) (f : Frame)
    (traffic : List (Port × Frame)) (ok : judge c h p f = .accepted) :
    judge c (observe c (advance c h p f) traffic) p f ≠ .accepted := by
  have seen : fresh (advance c h p f) f.body.counter = false := by
    simp [advance, ok, fresh]
  intro acceptedAgain
  have still := remains_stale c _ traffic _ seen
  exact Bool.false_ne_true (still.symm.trans (accepted_checks _ _ _ _ acceptedAgain).newer)

/-- One small sender and a tested payload bound. -/
def exampleChannel : Channel := ⟨42, 7, 9, 4⟩

/-- A three-octet serialized payload at counter five. -/
def exampleBody : Body := ⟨42, 35, 5, 7, 9, [1, 2, 3]⟩

/-- Seal a fixture with a valid numerical CRC and matching source identifier. -/
def sealExample (b : Body) : Frame := ⟨b, crc (covered b), b.dataId⟩

/-- The correctly checked example frame. -/
def exampleFrame : Frame := sealExample exampleBody

/-- The spec's residual case of a sender computing a consistent check over wrong data. -/
def wrongData : Body := { exampleBody with payload := [1, 2, 4] }

#guard crc [49,50,51,52,53,54,55,56,57] == 0x995DC9BBDF1939FA
#guard bigEndian 4 0x12345678 = [0x12, 0x34, 0x56, 0x78]
#guard judge exampleChannel (some 4) .dedicated exampleFrame = .accepted
#guard judge exampleChannel (some 5) .dedicated exampleFrame = .stale
#guard judge exampleChannel (some 6) .dedicated exampleFrame = .stale
#guard judge exampleChannel (some 4) .qm exampleFrame = .excluded
#guard judge exampleChannel none .otherPeer exampleFrame = .excluded
#guard judge exampleChannel none .dedicated { exampleFrame with body := wrongData } = .corrupt
#guard judge exampleChannel none .dedicated (sealExample wrongData) = .accepted
#guard judge exampleChannel none .dedicated (sealExample { exampleBody with extent := 36 }) = .corrupt
#guard judge exampleChannel none .dedicated (sealExample { exampleBody with dataId := 43 }) = .undeclared
#guard judge exampleChannel none .dedicated { exampleFrame with sourceId := 43 } = .mismatch
#guard judge exampleChannel none .dedicated (sealExample { exampleBody with start := 6 }) = .wrongEpoch
#guard judge { exampleChannel with maxBytes := 2 } none .dedicated exampleFrame = .oversized
#guard observe exampleChannel (some 4) [(.qm, exampleFrame), (.dedicated, exampleFrame)] = some 5

end UPProtocol.Safety.ProtectedTopic
