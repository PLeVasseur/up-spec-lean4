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

/-- The fieldless frame passes all six checks but a declared allocation can still fail. -/
theorem fieldless_allocation_boundary :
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

variable {α : Type}

/-- Six valid byte checks permit only publication or declared resource exhaustion,
including through the protected XCDR2 adapter (req~wire-xcdr2-decode-complete~1). -/
theorem xcdr_publication (e : XCDR2.Endpoint) (bs : Bytes) (id : Nat)
    (writeAlloc readAlloc available : Bool) (ready : XCDR2.ready e = true)
    (w : XCDR2.Schema) (h : XCDR2.structural e bs = some w)
    (scan : XCDR2.scan 8 w (XCDR2.bodyBytes bs) = true) :
    ∃ v, XCDR2.decode e bs = some v ∧
      decodeBody (xcdrContract e id writeAlloc readAlloc) bs available =
        if readAlloc && !available then .error .allocationFailed else .ok v := by
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp ((XCDR2.decode_iff e bs ready).mpr ⟨w,h,scan⟩)
  exact ⟨v,hv,by simp [decodeBody,xcdrContract,hv]⟩

/-- Setup includes the whole header and the minimum success payload in both limits. -/
theorem usable (d : Composition α) (valid : setup d = true) :
    headerSize d.kind + d.inner.minimum ≤ d.maxExtent ∧ d.maxExtent < 2^32 ∧
    headerSize d.kind + d.inner.minimum ≤ d.routeBound ∧
    d.deployment.native ≠ some d.outer := by
  simp [setup,Rpc.Deployment.valid] at valid
  cases h : d.deployment.native <;> simp [h] at valid <;> grind

/-- The protection wrapper consumes its reservation even if the declared allocation fails. -/
theorem protected_consumes (d : Composition α) (s t : Sender) (v : α) (available : Bool)
    (enabled : setup d = true) (route : d.kind ≠ .response) (lock : reserve s = .ok t) :
    let next := (sendProtected d s v available).1
    next.next = s.next + 1 ∧ next.busy = false := by
  have advanced := (reserve_once s t lock).2.1
  simp [sendProtected,enabled,route,lock]
  split
  · exact ⟨advanced,rfl⟩
  split <;> exact ⟨advanced,rfl⟩

/-- The response path uses the actual raw check, ahead of time, length and CRC. -/
theorem reply_stops (c : Rpc.Client) (tie : Rpc.Tenure) (d : Composition α)
    (p : Rpc.Packet) (now : Nat) (avail : Bool) (token : Rpc.Claim c)
    (tied : Rpc.correlate c tie = some token) (missing : member c.plan p.sender = false) :
    let r := receiveReply c tie d p now avail
    r.gates = [.membership] ∧ r.charge = some (Rpc.debit c.plan.key .membership) ∧
      r.update.call = Rpc.refuse token .membership := by
  simp [receiveReply,tied,Rpc.screen,missing,Rpc.Screen.trace,Rpc.step]

/-- Missing raw membership precludes time, format, payload, slot and codec checks. -/
theorem ingress_stops (d : Composition α) (t : Table) (a : Arrival) (outer : Nat)
    (present available : Bool) (missing : member t.plan a.sender = false) :
    receiveValue d t a outer present available =
      ⟨⟨t,.membership⟩,none,some (Rpc.debit t.plan.key .membership),[.membership]⟩ := by
  simp [receiveValue,ingress,Rpc.screen,missing,receiptOf,stopped,Rpc.Screen.trace]

/-- No missing protection or time failure can update sender state. -/
theorem unprotected (d : Composition α) (t : Table) (a : Arrival) (outer : Nat)
    (present available : Bool) (known : member t.plan a.sender = true) (time : a.onTime = true)
    (bad : present = false ∨ outer ≠ d.outer) :
    receiveValue d t a outer present available =
      ⟨⟨t,.unprotected⟩,none,some (Rpc.debit t.plan.key .unprotected),
        [.membership,.time,.protection]⟩ := by
  rcases bad with h | h <;>
    simp [receiveValue,ingress,Rpc.screen,known,time,h,receiptOf,stopped,Rpc.Screen.trace]

/-- Replay commit survives every inner outcome, including invalid data and allocation failure. -/
theorem committed_on_failure (d : Composition α) (t : Table) (a : Arrival) (outer : Nat)
    (present available : Bool) :
    (receiveValue d t a outer present available).receipt =
      receiptOf t (ingress d t a outer present) := rfl

/-- A failed correlation cannot change a new call's record or run membership. -/
theorem failed_tie (c : Rpc.Client) (t : Rpc.Tenure) (d : Composition α)
    (pkt : Rpc.Packet) (now : Nat) (avail : Bool) (bad : t ≠ c.tenure) :
    receiveReply c t d pkt now avail = ⟨{call := c},none,none,[]⟩ := by
  simp [receiveReply,Rpc.correlate,bad]

/-- Inner failure cannot undo a forward high-water advance or an accepted late mark. -/
theorem committed_window (d : Composition α) (t : Table) (a : Arrival) (available : Bool)
    (i : Nat) (r : Reference) (memberOK : member t.plan a.sender = true) (time : a.onTime = true)
    (valid : setup d = true) (kind : d.kind = incoming t.plan.key)
    (pass : preflight t a = .ok i) (free : (t.cells i).held = none)
    (here : reference (t.cells i).state = some r)
    (same : (stamp a.payload).incarnation = r.incarnation)
    (legal : (judge (t.policy i).route r.window (stamp a.payload).counter).refusal = none) :
    let after := (receiveValue d t a d.outer true available).receipt.table
    ∃ next, reference (after.cells i).state = some next ∧
      next.window.high = max r.window.high (stamp a.payload).counter ∧
      Remembered next.window (stamp a.payload).counter := by
  have gate : ingress d t a d.outer true = .checked (receive t a) := by
    simp [ingress,Rpc.screen,memberOK,time,valid,kind]
  dsimp only
  rw [committed_on_failure,gate,receiptOf]
  obtain ⟨state,_,_⟩ := current_commit _ _ _ _ pass free here same
  exact ⟨_,state,high_after _ _ _,delivery_marks _ _ _ legal⟩

end UPProtocol.Wires.Serialized
