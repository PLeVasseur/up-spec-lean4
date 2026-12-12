import UPProtocol.Spec.Wires.Serialized
import UPProtocol.Thm.Wires.Slots
import UPProtocol.Thm.Wires.Xcdr

/-!
# Checked formats, storage and protected delivery

## Main definitions
send and read use fixed formats. receiveValue commits replay before inner decode.

## Main theorems
read_counted and committed_on_failure separate complete input from storage and replay.

## up-spec References
* up-l1/wires/serialized/format-and-encoding.adoc (req~wire-serialized-one-format~1)
* up-l1/wires/serialized/decoding-refusals-and-examples.adoc
  (req~wire-serialized-decode-input-only~1)
-/

namespace UPProtocol.Wires.Serialized

open E2E

open Replay

/-- Successful parsing of the counted contract accounts for every supplied octet. -/
theorem read_counted (bs v : Bytes) (ok : parse .counted bs = some v) :
    4 + v.length = bs.length ∧ readLE (bs.take 4) = v.length ∧ v = bs.drop 4 := by
  simp [parse] at ok
  obtain ⟨⟨_,_⟩,rfl⟩ := ok
  rw [List.length_drop]
  exact ⟨by omega, by omega, rfl⟩

/-- Cleanup restores storage and sends no prefix on every codec refusal. -/
theorem write_cleanup (f : Format) (g : Grant) (v : Bytes) (alloc : Bool) (r : Write)
    (out : send f g v alloc = some r) (bad : r.failure.isSome = true) :
    r.storage = g.storage ∧ r.sent = none ∧ r.held = false := by
  unfold send at out
  grind

/-- A published prefix is exactly the selected value's complete encoding, within both limits. -/
theorem sent_bytes (f : Format) (g : Grant) (v : Bytes) (alloc : Bool) (r : Write) (n : Nat)
    (out : send f g v alloc = some r) (done : r.sent = some n) :
    approved f = true ∧ n ≤ g.capacity ∧ n ≤ g.bound ∧
      render f.codec v = some (r.storage.take n) := by
  unfold send at out
  split at out
  · contradiction
  split at out
  · cases out; contradiction
  · rename_i bs rendered
    split at out
    · cases out; contradiction
    split at out
    · cases out; contradiction
    cases out
    cases done
    simp [rendered]
    grind

-- SPEC-GAP [A03-S09]: a byte-complete input can still meet a failed allocation point.
/-- The fieldless frame passes all six checks but a declared allocation can still fail. -/
theorem allocation_counterexample :
    let e : XCDR2.Endpoint := ⟨[],[],8⟩
    let bs : Bytes := [0,9,0,0,0,0,0,0]
    XCDR2.decode e bs = some [] ∧ readXcdr e bs false = .error .allocationFailed :=
  ⟨rfl,rfl⟩

/-- With available resources all six-check inputs publish a value. -/
theorem allocation_available (e : XCDR2.Endpoint) (bs : Bytes)
    (ok : XCDR2.ready e = true) (w : XCDR2.Schema)
    (h : XCDR2.structural e bs = some w) (scan : XCDR2.scan 8 w (XCDR2.bodyBytes bs) = true) :
    ∃ v, readXcdr e bs true = .ok v := by
  obtain ⟨v,eq⟩ := Option.isSome_iff_exists.mp ((XCDR2.decode_iff e bs ok).mpr ⟨w,h,scan⟩)
  exact ⟨v, by rw [readXcdr, eq]; rfl⟩

/-- Replay commit survives every inner outcome, including invalid data and allocation failure. -/
theorem committed_on_failure (d : Composition) (t : Table) (a : Arrival) (outer : Nat)
    (present available : Bool) (prior : Bytes) :
    (receiveValue d t a outer present available prior).receipt =
      receive t {a with
        formatOK :=
          a.formatOK && setup d && present &&
          decide (outer = d.outer ∧ a.payload.length ≤ d.maxExtent)} := by
  unfold receiveValue
  dsimp only
  split <;> try rfl
  split <;> rfl

/-- A failed correlation cannot change a new call's record or run membership. -/
theorem failed_tie (c : Rpc.Client) (t : Rpc.Tenure) (d : Composition)
    (pkt : Rpc.Packet) (now : Nat) (bad : t ≠ c.tenure) :
    receiveReply c t d pkt now = ⟨c,none,none⟩ := by
  simp [receiveReply,Rpc.correlate,bad]

/-- Inner failure cannot undo a forward high-water advance or an accepted late mark. -/
theorem committed_window (d : Composition) (t : Table) (a : Arrival) (outer : Nat)
    (present available : Bool) (prior : Bytes) (i : Nat) (r : Reference)
    (pass : preflight t {a with
      formatOK := a.formatOK && setup d && present &&
        decide (outer = d.outer ∧ a.payload.length ≤ d.maxExtent)} = .ok i)
    (free : (t.cells i).held = none) (here : reference (t.cells i).state = some r)
    (same : (stamp a.payload).incarnation = r.incarnation)
    (legal : (judge (t.policy i).route r.window (stamp a.payload).counter).refusal = none) :
    let after := (receiveValue d t a outer present available prior).receipt.table
    ∃ next, reference (after.cells i).state = some next ∧
      next.window.high = max r.window.high (stamp a.payload).counter ∧
      Remembered next.window (stamp a.payload).counter := by
  dsimp only
  rw [committed_on_failure]
  obtain ⟨state,_,_⟩ := current_commit _ _ _ _ pass free here same
  exact ⟨_,state,high_after _ _ _,delivery_marks _ _ _ legal⟩

end UPProtocol.Wires.Serialized
