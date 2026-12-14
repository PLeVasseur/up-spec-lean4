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
  simp [setup,Rpc.Deployment.valid,Rpc.Deployment.assigns] at valid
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
  simp [receiveReply,receiveReplyClocked,tied,Rpc.screen,missing,Rpc.Screen.trace,Rpc.step,
    Rpc.Failure.chargesFrame]

/-- Missing raw membership precludes time, format, payload, slot and codec checks. -/
theorem ingress_stops (d : Composition α) (t : Table) (a : Arrival) (outer : Nat)
    (present available : Bool) (missing : member t.plan a.sender = false) :
    receiveValue d t a outer present available =
      ⟨⟨t,.membership⟩,none,some (Rpc.debit t.plan.key .membership),[.membership]⟩ := by
  simp [receiveValue,ingress,Rpc.screen,missing,receiptOf,stopped,Rpc.Screen.trace]

/-- Missing protection on an on-time frame leaves sender state unchanged.
For expired arrivals (`a.onTime = false`), see `expired_before_unprotected`. -/
theorem unprotected (d : Composition α) (t : Table) (a : Arrival) (outer : Nat)
    (present available : Bool) (known : member t.plan a.sender = true) (time : a.onTime = true)
    (bad : present = false ∨ outer ≠ d.outer) :
    receiveValue d t a outer present available =
      ⟨⟨t,.unprotected⟩,none,some (Rpc.debit t.plan.key .unprotected),
        [.membership,.time,.protection]⟩ := by
  rcases bad with h | h <;>
    simp [receiveValue,ingress,Rpc.screen,known,time,h,receiptOf,stopped,Rpc.Screen.trace]

/-- An expired arrival (`a.onTime = false`) stops at the time gate with `.ttl`
before protection or replay checks, leaving sender state unchanged. -/
theorem expired_before_unprotected (d : Composition α) (t : Table) (a : Arrival) (outer : Nat)
    (present available : Bool) (known : member t.plan a.sender = true) (late : a.onTime = false) :
    receiveValue d t a outer present available =
      ⟨⟨t,.ttl⟩,none,some (Rpc.debit t.plan.key .ttl),[.membership,.time]⟩ := by
  simp [receiveValue,ingress,Rpc.screen,known,late,receiptOf,stopped,Rpc.Screen.trace]

/-- Projection lemma: `receiveValue`'s receipt is definitionally the ingress
receipt, independent of `available` and inner decode outcome. For substantive replay-window
advancement on inner decode failure, see `committed_window`. -/
theorem committed_on_failure (d : Composition α) (t : Table) (a : Arrival) (outer : Nat)
    (present available : Bool) :
    (receiveValue d t a outer present available).receipt =
      receiptOf t (ingress d t a outer present) := rfl

/-- A failed correlation cannot change a new call's record or run membership. -/
theorem failed_tie (c : Rpc.Client) (t : Rpc.Tenure) (d : Composition α)
    (pkt : Rpc.Packet) (now : Nat) (avail : Bool) (bad : t ≠ c.tenure) :
    receiveReply c t d pkt now avail = ⟨{call := c},none,none,[]⟩ := by
  simp [receiveReply,receiveReplyClocked,Rpc.correlate,bad]

/-- Inner failure cannot undo a forward high-water advance or an accepted late mark. -/
theorem committed_window (d : Composition α) (t : Table) (a : Arrival) (available : Bool)
    (i : Nat) (r : Reference) (memberOK : member t.plan a.sender = true) (time : a.onTime = true)
    (valid : setup d = true) (kind : d.kind = incoming t.plan.key)
    (fits : a.payload.length ≤ d.maxExtent) (pass : preflight t a = .ok i)
    (free : (t.cells i).held = none)
    (here : reference (t.cells i).state = some r)
    (same : (stamp a.payload).incarnation = r.incarnation)
    (legal : (judge (t.policy i).route r.window (stamp a.payload).counter).refusal = none) :
    let after := (receiveValue d t a d.outer true available).receipt.table
    ∃ next, reference (after.cells i).state = some next ∧
      next.window.high = max r.window.high (stamp a.payload).counter ∧
      Remembered next.window (stamp a.payload).counter := by
  have gate : ingress d t a d.outer true = .checked (receive t a) := by
    simp [ingress,Rpc.screen,memberOK,time,valid,kind,Nat.not_lt.mpr fits]
  dsimp only
  rw [committed_on_failure,gate,receiptOf]
  obtain ⟨state,_,_⟩ := current_commit _ _ _ _ pass free here same
  exact ⟨_,state,high_after _ _ _,delivery_marks _ _ _ legal⟩

/-- When `setup` succeeds for an XCDR2 composition, every admitted writer schema
(including longer evolved writers) fits inside `d.maxExtent` alongside the E2E header. -/
theorem xcdr_all_writers_fit (e : XCDR2.Endpoint) (id : Nat) (wa ra : Bool)
    (d : Composition XCDR2.Value)
    (hInner : d.inner = xcdrContract e id wa ra) (hSetup : setup d = true)
    (w : XCDR2.Schema) (hw : w ∈ XCDR2.writers e) :
    headerSize d.kind + XCDR2.extent w ≤ d.maxExtent := by
  have hMaxEq : headerSize d.kind + XCDR2.maxInput e = d.maxExtent := by
    simp [setup, hInner, xcdrContract, Contract.effectiveMaxInput] at hSetup
    exact hSetup.1.1.2
  have hWriterLe : XCDR2.extent w ≤ XCDR2.maxInput e := by
    have hMem : XCDR2.extent w ∈ (XCDR2.writers e).map XCDR2.extent :=
      List.mem_map_of_mem hw
    have fold_ge : ∀ (xs : List Nat) (acc x : Nat), (x = acc ∨ x ∈ xs) → x ≤ xs.foldl max acc := by
      intro xs
      induction xs with
      | nil =>
        intro acc x hx
        rcases hx with rfl | hm
        · exact Nat.le_refl _
        · cases hm
      | cons a xs ih =>
        intro acc x hx
        simp only [List.foldl_cons]
        rcases hx with rfl | hm
        · exact Nat.le_trans (Nat.le_max_left _ _) (ih (max x a) (max x a) (.inl rfl))
        · rcases List.mem_cons.mp hm with rfl | htail
          · exact Nat.le_trans (Nat.le_max_right _ _) (ih (max acc x) (max acc x) (.inl rfl))
          · exact ih (max acc a) x (.inr htail)
    exact fold_ge ((XCDR2.writers e).map XCDR2.extent) 0 (XCDR2.extent w) (.inr hMem)
  omega

/-- An accepted reply never exceeds the composition's own ceiling. -/
theorem reply_extent_fits (c : Rpc.Client) (d : Composition α) (p : Rpc.Packet) (avail : Bool)
    (o : Rpc.Outcome α) (ok : checkReply c d p avail = .ok o) : p.bytes.length ≤ d.maxExtent := by
  apply Nat.le_of_not_lt
  intro big
  unfold checkReply at ok
  split at ok
  · simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at ok
    split at ok
    · simp at ok
    · simp at ok
  · simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at ok
    split at ok <;> simp at ok

/-- A request frame longer than the ceiling stops at the encoding stage before the
replay commit; the table is unchanged and nothing is read back. -/
theorem oversize_not_committed (d : Composition α) (t : Table) (a : Arrival) (available : Bool)
    (memberOK : member t.plan a.sender = true) (time : a.onTime = true)
    (valid : setup d = true) (kind : d.kind = incoming t.plan.key)
    (big : d.maxExtent < a.payload.length) :
    let r := receiveValue d t a d.outer true available
    r.receipt = ⟨t,.encoding⟩ ∧ r.readback = none := by
  simp [receiveValue,ingress,Rpc.screen,memberOK,time,valid,kind,big,receiptOf]

/-- Setup binds the outer identifier to this composition's exact description. -/
theorem setup_assigns (d : Composition α) (ok : setup d = true) :
    (d.outer, d.described) ∈ d.deployment.serialized := by
  simp [setup, Rpc.Deployment.assigns] at ok
  exact ok.1.1.1.1.1.2

private theorem unique_value {β : Type} (l : List (Nat × β)) (nd : (l.map (·.1)).Nodup)
    (k : Nat) (a b : β) (ha : (k, a) ∈ l) (hb : (k, b) ∈ l) : a = b := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at nd
    rcases List.mem_cons.mp ha with ea | ma <;> rcases List.mem_cons.mp hb with eb | mb
    · rw [← ea] at eb; exact (Prod.mk.inj eb).2.symm
    · exact absurd ⟨(k, b), mb, by rw [← ea]⟩ nd.1
    · exact absurd ⟨(k, a), ma, by rw [← eb]⟩ nd.1
    · exact ih nd.2 ma mb

/-- Injectivity across enabled compositions: two compositions that pass setup
in one deployment with the same identifier have the same whole on-wire format description:
inner grammar and version, and the presence and grammar of error and refusal detail. -/
theorem same_id_same_format (d e : Composition α) (okd : setup d = true) (oke : setup e = true)
    (shared : d.deployment = e.deployment) (same : d.outer = e.outer) :
    d.described = e.described := by
  have vd : d.deployment.valid = true := by simp [setup] at okd; exact okd.1.1.1.1.1.1.2
  simp only [Rpc.Deployment.valid, Bool.and_eq_true, decide_eq_true_eq] at vd
  have nd : (d.deployment.serialized.map (·.1)).Nodup := (List.nodup_append.mp vd.1.1).2.1
  have hd := setup_assigns d okd
  have he := setup_assigns e oke
  rw [← shared, ← same] at he
  exact unique_value _ nd _ _ _ hd he

/-- A detail format's wire identity fixes its codec. -/
theorem codec_of_grammarId (f g : Format) (h : f.grammarId = g.grammarId) : f.codec = g.codec := by
  simp only [Format.grammarId, Rpc.Grammar.mk.injEq] at h
  cases hf : f.codec <;> cases hg : g.codec <;> simp_all [Codec.grammar]

private theorem map_codec (x y : Option Format)
    (h : x.map Format.grammarId = y.map Format.grammarId) :
    x.map Format.codec = y.map Format.codec := by
  cases x <;> cases y <;> simp_all
  exact codec_of_grammarId _ _ h

/-- Under one identifier in one deployment, every response row has the same detail
presence and detail codec, so a valid advisory carrying `[1]` cannot be raw detail under one
enabled composition and an invalid counted body under another. -/
theorem same_id_same_details (d e : Composition α) (okd : setup d = true) (oke : setup e = true)
    (shared : d.deployment = e.deployment) (same : d.outer = e.outer) (row : Nat) :
    (details d row).map Format.codec = (details e row).map Format.codec := by
  have h := same_id_same_format d e okd oke shared same
  simp only [Composition.described, Rpc.Described.mk.injEq] at h
  unfold details
  split
  · exact map_codec _ _ h.2.2.2.1
  · exact map_codec _ _ h.2.2.2.2

/-- Counted strings have a finite grammar maximum; raw strings have none. -/
theorem counted_bounded (f : Format) (h : f.codec = .counted) :
    (bytesContract f).sizeClass = .bounded (4 + (2^32 - 1)) := by
  simp [bytesContract, Contract.sizeClass, h]

/-- The reservation never exceeds the composition ceiling, the route bound, or the
header plus any finite inner bound. -/
theorem reservation_bounds (d : Composition α) :
    reservation d ≤ d.maxExtent ∧ reservation d ≤ d.routeBound ∧
      d.inner.bound.all (fun n => reservation d ≤ headerSize d.kind + n) := by
  unfold reservation
  cases d.inner.bound <;> simp <;> omega

end UPProtocol.Wires.Serialized
