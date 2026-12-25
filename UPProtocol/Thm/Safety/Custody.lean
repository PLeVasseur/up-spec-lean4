import UPProtocol.Spec.Safety.Custody

/-! # Issuance, lifetime and cleanup witnesses -/
namespace UPProtocol.Platform

/-- The public constructor cannot issue the unbound sentinel or truncate high bits. -/
theorem origin_exact (n : Nat) (o : TransportOrigin) (h : transportOrigin n = some o) :
    0 < o.value.toNat ∧ o.value.toNat = n := by
  unfold transportOrigin at h
  split at h
  · next bound =>
    cases h
    simp [Nat.mod_eq_of_lt bound.2, bound.1]
  · contradiction

/-- Monotone, issuer-scoped route identities with no wrap to a live lease. -/
theorem binding_identity (b next : Bank) (saved : Option Bank) (id : Binding) (r : Nat)
    (h : bindRoute b saved r = some (next, id)) :
    saved = some b ∧ id.origin = b.origin ∧ id.bank = b.bank ∧ id.route = r ∧
      b.high < id.generation ∧ id.generation = next.high ∧ next.high < 2^64 := by
  unfold bindRoute at h
  split at h <;> simp_all
  rw [← h.1, ← h.2]
  simp_all

/-- No mutation or fabricated UUID when the durable state disagrees. -/
theorem stale_issuer (b : Bank) (saved : Option Bank) (rev id gen : Nat) (t : Option Nat)
    (draw : Draw) (h : saved ≠ some b) : issueDurable b saved rev id gen t draw = (b, none) := by
  simp [issueDurable, h]

/-- Every successful issue atomically extends the exact preserved log by the emitted ID. -/
theorem committed_issue (b next : Bank) (rev id gen : Nat) (t : Option Nat) (draw : Draw)
    (uuid : Basics.UUID) (h : issueDurable b (some b) rev id gen t draw = (next, some uuid)) :
    ∃ v, next.history = v :: b.history ∧ v.pack = uuid := by
  unfold issueDurable at h
  simp only [ne_eq, not_true_eq_false, ite_false] at h
  split at h
  · simp at h
  · cases h
    exact ⟨_, rfl, rfl⟩

/-- A foreign or retired lease can neither publish nor consume queue credit nor close a route. -/
theorem foreign_owner (s : ChannelState) (id : Binding) (h : Transport.Handle)
    (i : Nat) (bad : id ≠ s.binding) :
    offerSample s id h i .normal = (.failedPrecondition, s) ∧
    takeOwnedSample s id h i false = (.failedPrecondition, none, s) ∧
    controlRoute s id h .close none = (some .failedPrecondition, s) := by
  simp [offerSample, takeOwnedSample, controlRoute, bad]

/-- Unconfirmed return can never release a permit. -/
theorem still_charged (s : ChannelState) (id : Binding) (t : Transport.Ticket) :
    returnSample s id t false = none := by simp [returnSample]

/-- Returned tickets stay in the historical loss report. -/
theorem loss_persistent (s next : ChannelState) (id : Binding) (t : Transport.Ticket)
    (h : returnSample s id t true = some next) : next.loss = s.loss := by
  unfold returnSample at h
  split at h
  · cases hp : Transport.cleanup s.port t <;> simp [hp] at h
    rw [← h]
  · contradiction

/-- Presence is conserved even when the reserved extent is zero. -/
theorem presence_preserved (fixed : Bool) (a b : Option Nat) (h : extentAllowed fixed a b) :
    a.isSome = b.isSome ∧ b.getD 0 ≤ a.getD 0 := by
  cases a <;> cases b <;> simp_all [extentAllowed]

/-- A gap at any depth reads as zero, independent of the old backing. -/
theorem padding_zero (mask : List Bool) (xs : List UInt8) (i : Nat)
    (h : mask[i]? = some false) : (clearedImage mask xs)[i]? = some 0 := by
  simp [clearedImage, List.getElem?_zipIdx, h]

/-- The very grant installed with the ABI covers the selected route slot.
Its full typed interval lies in the initialized prefix of the live backing. -/
theorem typed_lifetime (site : TargetParams) (reg : List NativeAbiDescriptor)
    (a : NativeAbiDescriptor) (r : Region) (l : LeaseFacts) (s : ChannelState)
    (id : Binding) (t : Transport.Ticket) (ok : typedRead site reg a r l s id t) :
    let route := s.contract.1
    let start := Transport.ZeroCopy.physicalByte r.base route t.key.index 0
    id = s.binding ∧ t ∈ s.port.held ∧ l.live = true ∧ l.returned = false ∧
      l.generation = id.generation ∧ s.native = some (a, r) ∧ l.backing = r.backing ∧
      l.mapping = s.mapping ∧ route.number = t.key.route ∧ l.slot = t.key.index ∧
      t.key.index < route.slots ∧ r.base ≤ start ∧ start + a.extent ≤ r.base + l.initialized ∧
      l.initialized ≤ r.bytes := by
  simp only [typedRead, Bool.and_eq_true, stableView, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨facts, _⟩, _⟩, back, mapping, gen, slot, idx, _, _, fit, size, _, live, ret, _⟩ := ok
  obtain ⟨owner, key, held, number, grant, _, _, mapped, bound, stride, slots, _⟩ := facts
  rw [stride] at fit
  rw [slots] at idx
  refine ⟨owner, held, live, ret, gen.trans bound, grant, back, mapping.trans mapped,
    number.trans key, slot, idx, ?_, ?_, size⟩
  · simp [Transport.ZeroCopy.physicalByte]
  · simpa [Transport.ZeroCopy.physicalByte, Transport.ZeroCopy.offset, Nat.succ_mul,
      Nat.add_assoc] using Nat.add_le_add_left fit r.base

/-- Physical release, quiescence and full erasure precede reuse. -/
theorem clean_regrant (grant : Region) (l : LeaseFacts) (f : RevokeFence) (w : SlotWipe)
    (h : recycle grant l f w) :
    l.returned = true ∧ f.quiescent ∧ grant.backing = l.backing ∧ grant.mapping = l.mapping ∧
      grant.generation = l.generation ∧ w.region = grant ∧ w.slot = l.slot ∧
      w.bytes.length = grant.stride ∧ ∀ b ∈ w.bytes, b = 0 := by
  simp only [recycle, reclaimable, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨ret, _⟩, quiet, _, back, mapping, gen, _, _, _, _, wipe⟩ := h
  exact ⟨ret, quiet, back, mapping, gen, wipe⟩

#guard (transportOrigin 0).isNone
#guard (transportOrigin (2^64)).isNone
#guard (transportOrigin (2^64 - 1)).isSome
#guard clearedImage [true, false, false, false, true, false] [7, 170, 85, 17, 8, 99] ==
       [7, 0, 0, 0, 8, 0]
#guard !extentAllowed false none (some 0)
#guard extentAllowed true (some 0) (some 0)
#guard !extentAllowed true (some 2) (some 1)
#guard extentAllowed false (some 2) (some 1)
#guard !extentAllowed false (some 1) (some 2)

private def bank? : Option Bank := (transportOrigin 1).map fun o => ⟨o, 9, 0, []⟩

#guard bank?.any fun b =>
  let draw := fromBytes .basicsV7 1 1 true (List.replicate 8 255)
  let full := { b with history := [⟨1000, 4095, 1⟩] }
  (bindRoute b none 3).isNone && (bindRoute b (some b) 3).isSome &&
  (issueDurable b (some b) 0 1 1 (some 1000) draw).2.isSome &&
  issueDurable full (some full) 1 1 1 (some 1000) draw == (full, none) &&
  issueDurable full (some full) 1 1 1 (some 999) draw == (full, none) &&
  issueDurable full (some full) 0 1 1 (some 1001) draw == (full, none) &&
  (issueDurable full (some full) 1 1 1 (some 1001) draw).2.isSome

private def route : Transport.Route :=
  { number := 3, source := ⟨"", 1, 1, 1, 32769⟩, storage := .zeroCopy, policy := .evict }

/-- Drive the real queue through overload, return refusal, confirmation and close. -/
theorem overrun_and_cleanup :
    (do
      let b ← bank?
      let (_, id) ← bindRoute b (some b) 3
      let h ← Transport.admitRoute route { storage := .zeroCopy }
      let s := ChannelState.mk id (h.route, h.capability) 7 none {} [] 0 2
      let a := (offerSample s id h 0 .normal).2
      let p := (offerSample a id h 1 .ackLost).2
      let lost ← p.loss.head?
      let back ← returnSample p id lost true
      let (status, some t, held) := takeOwnedSample back id h 0 false | none
      let (closed, endState) := controlRoute held id h .close none
      return p.port.pending == [lost] && p.port.tickets.length == 2 &&
        (returnSample p id lost false).isNone && (returnSample back id lost true).isNone &&
        status == .ok && t.key.index == 1 && closed == some .ok && endState.port.held == [t]
      : Option Bool) = some true := by decide +kernel

end UPProtocol.Platform

namespace UPProtocol.Platform

/-- A foreign pool cannot consume this private writer. The matching pool releases it once. -/
theorem mismatched_pool_and_return :
    (do
      let h ← Transport.admitRoute route { storage := .zeroCopy }
      let p ← Transport.ZeroCopy.initial h
      let m : Transport.Message := { id := ⟨0, 0⟩, kind := .publish, source := route.source }
      let .ok (k, loan) := Transport.ZeroCopy.grant h p 0 m | none
      let foreign := { loan with bound := ({ route with number := 4 }, h.capability) }
      let returned ← Transport.ZeroCopy.giveBack h loan k
      return (Transport.ZeroCopy.giveBack h foreign k).isNone &&
        (Transport.ZeroCopy.giveBack h returned k).isNone && returned.returns == 1
      : Option Bool) = some true := by decide +kernel

private def lease : LeaseFacts := ⟨9, 7, 1, 0, 8, true, 1, 0, 0, 0, false⟩

#guard bank?.any fun b =>
  let exhausted := { b with high := 2^64 - 1 }
  (bindRoute exhausted (some exhausted) 1).isNone

#guard bank?.any fun b =>
  let target : TargetParams := ⟨.bits32, .littleEndian, none, none, 8, true, false, 256⟩
  let a : NativeAbiDescriptor := ⟨1, 0, 4, 5, 1, .bits32, .littleEndian, [0], 8, 8⟩
  let r : Region := ⟨9, 7, 1, .rx, 0, 4096, 8, 8, 1, 8⟩
  let id : Binding := ⟨b.origin, b.bank, 3, 1⟩
  let t : Transport.Ticket := ⟨⟨3, 0, 1⟩, 0⟩
  let spec := { route with wire := .native 4 8 8, encoding := 0, maxBytes := 8, slots := 1 }
  let cap : Transport.Capability := { storage := .zeroCopy, layouts := [4] }
  let s := ChannelState.mk id (spec, cap) 7 (some (a, r)) { held := [t] } [] 1 1
  let bad := { a with encoding := 2 }
  let badRoute := { spec with encoding := 2 }
  typedRead target [a] a r lease s id t &&
    !typedRead target [bad] bad r lease
      { s with contract := (badRoute, cap), native := some (bad, r) } id t &&
    !typedRead target [a] a r lease s { id with bank := 10 } t &&
    !typedRead target [a] a r { lease with returned := true } s id t &&
    !typedRead target [a] a r lease { s with port := {} } id t &&
    !typedRead target [{ a with abi := 6 }] a r lease s id t

#guard bank?.any fun b =>
  let spec := { route with wire := .native 4 8 8 }
  (Transport.admitRoute spec { storage := .zeroCopy, layouts := [4] }).any fun h =>
    let site : TargetParams := ⟨.bits32, .littleEndian, none, none, 8, true, false, 256⟩
    let a : NativeAbiDescriptor := ⟨1, 0, 4, 5, 1, .bits32, .littleEndian, [0], 8, 8⟩
    let r : Region := ⟨9, 7, 1, .rx, 0, 4096, 128, 64, 2, 8⟩
    let id : Binding := ⟨b.origin, b.bank, 3, 1⟩
    let t : Transport.Ticket := ⟨⟨3, 1, 1⟩, 0⟩
    let s := ChannelState.mk id (h.route, h.capability) 7 (some (a, r)) { held := [t] } [] 1 1
    let read := fun (v : Region) n =>
      typedRead site [a] a v { lease with backing := v.backing, slot := 1, initialized := n } s id t
    !read { r with stride := 8 } 16 && !read { r with backing := 8 } 72 &&
      !read { r with base := 8192 } 72 && !read r 16 && !read r 71 && read r 72

#guard let l := { lease with returned := true, readers := 0 }
       let r : Region := ⟨9,7,1,.rx,0,4096,8,8,1,8⟩
       let w : SlotWipe := ⟨r,0,List.replicate 8 0⟩
       let clear := recycle r l ⟨1,true,0⟩
       clear w && !clear { w with bytes := [] } && !clear { w with bytes := [0,0] } &&
         !clear { w with bytes := [0,0,0,0,0,0,0,1] } && !clear { w with slot := 1 } &&
         !clear { w with region.backing := 10 } && !clear { w with region.mapping := 8 } &&
         !clear { w with region.generation := 2 } && !clear { w with region.stride := 2 } &&
         !recycle r l ⟨1,true,1⟩ w && !recycle r lease ⟨1,true,0⟩ w &&
         !recycle r {l with initialized := 2} ⟨1,true,0⟩ { w with bytes := [0,0] } &&
         recycle r {l with initialized := 2} ⟨1,true,0⟩ w

theorem cut_idempotent (d : Drain) : sealDrain (sealDrain d).2 = sealDrain d := rfl

theorem cut_is_final (d : Drain) (id : Binding) (side : Direction) (n : Nat) :
    reserveCredit (sealDrain d).2 id side n = none := by simp [reserveCredit, sealDrain]

theorem lifetime_credit (d : Drain) (id : Binding) (side : Direction) (i : Nat) (ok : Bool) :
    (confirm d id side i ok).high = d.high ∧ (confirm d id side i ok).cut = d.cut := by
  unfold confirm
  split <;> exact ⟨rfl,rfl⟩

theorem drained_identity (d : Drain) (m : Mark) (ok : drained d m) :
    d.owner = m.owner ∧ d.side = m.side ∧ d.owed = [] := by
  simp [drained] at ok
  exact ⟨ok.1, ok.2.1, ok.2.2.2.2⟩

theorem close_idempotent (p : Transport.Port) : closePort (closePort p) = closePort p := by
  simp [closePort, Transport.Port.close]

theorem close_keeps_debt (p : Transport.Port) :
    (closePort p).tickets.length = p.tickets.length ∧ (closePort p).held = p.held := by
  simp [closePort, Transport.Port.close, Transport.Port.tickets]
  <;> omega

theorem service_idempotent (ps : List Transport.Port) : shutdown (shutdown ps) = shutdown ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [shutdown, close_idempotent, Function.comp_def] at ih ⊢

theorem join_barrier (p : Transport.Port) (h : joined p) :
    p.closed = true ∧ p.running = none ∧ p.tickets = [] := by
  simpa [joined, and_assoc] using h

/-- Separately issued route and service closes converge on the same physical barrier. -/
theorem coalesced (p : Transport.Port) (before after : List Transport.Port) :
    shutdown (before ++ closePort p :: after) = shutdown (before ++ p :: after) ∧
      joined (closePort (closePort p)) = joined (closePort p) := by
  simp [shutdown, close_idempotent]

/-- The cut cannot be advanced or reset by an acknowledgement. -/
theorem mark_lifetime (d : Drain) (owner : Binding) (side : Direction)
    (n : Nat) (returned : Bool) :
    (sealDrain (confirm (sealDrain d).2 owner side n returned)).1 = (sealDrain d).1 := by
  unfold confirm
  split <;> rfl

/-- Acknowledging the opposite direction changes neither physical nor lifetime credit. -/
theorem no_cross_credit (d : Drain) (owner : Binding) (side : Direction)
    (n : Nat) (wrong : d.side ≠ side) :
    reserveCredit d owner side n = none ∧ confirm d owner side n true = d := by
  simp [reserveCredit, confirm, Ne.symm wrong]

theorem reconciled (s : ChannelState) (qs : List Transport.Ticket) (r : PoolObservation)
    (ok : observePool s qs = some r) :
    r.free + r.queued + r.held + r.cleanup + r.quarantine = s.permits := by
  simp only [observePool] at ok
  split at ok
  · cases ok
    simp [Transport.Port.tickets] at *
    omega
  · contradiction

theorem one_turn (l : Listener) (rest : List Listener) (failed : Bool) :
    (pollOne (l :: rest) failed).take rest.length = rest := by
  simp [pollOne]

theorem retirement_fence (l : Listener) (g : Nat) (k n : Nat) :
    notify (retireListener l l.generation true) k n = retireListener l l.generation true ∧
      (g ≠ l.generation → acknowledge l g = l) := by
  simp [notify, retireListener, acknowledge]
  grind

theorem wake_before_retire (l : Listener) :
    retireReady (retireListener l l.generation true) = false := by
  simp [retireReady, retireListener]

/-- Even a zero-depth notification preserves an existing delivery obligation. -/
theorem notify_debt (l : Listener) (k n : Nat) (owed : l.wake) : (notify l k n).wake := by
  unfold notify
  split <;> simp [owed]

/-- Neither a fault nor a successful last callback acknowledges retirement. -/
theorem polling_debt (l : Listener) (failed : Bool) (cut : l.retiring) (owed : l.wake) :
    (l.poll failed).wake = true ∧ retireReady (l.poll failed) = false := by
  cases h : l.work <;> simp [Listener.poll, retireReady, h, cut, owed]

/-- With debt outstanding, a matching acknowledgement after drain is necessary and sufficient. -/
theorem final_delivery (l : Listener) (g : Nat) (cut : l.retiring) (owed : l.wake) :
    retireReady (acknowledge l g) ↔ g = l.generation ∧ l.work = [] := by
  unfold acknowledge
  split <;> simp_all [retireReady]

theorem reservation_bound (r : Transport.Route) (q : Reservation) (b : Binding) (cap : Nat)
    (ok : reserveRoute r q b cap) : q.owner = b ∧ 72 ≤ q.first.2 ∧ isPow2 q.alignment := by
  simp only [reserveRoute, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ⟨ok.1.1.1, ok.1.1.2.2.2.2.1, ok.1.2⟩

/-- The physical address computed by the transport is aligned, beyond the header
and has room for its entire stride, even for the last selectable index. -/
theorem slot_covered (r : Transport.Route) (q : Reservation) (b : Binding) (cap i : Nat)
    (ok : reserveRoute r q b cap) (index : i < r.slots) :
    slotAddr r q i = slotOrigin r q + i * r.stride ∧
      slotAddr r q i % r.alignment = 0 ∧ q.first.1 + q.first.2 ≤ slotAddr r q i ∧
      slotAddr r q i + r.stride ≤ cap := by
  simp only [reserveRoute, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨_, _, _, _, _, pos, _, _, _, _, fit⟩, _⟩, _⟩ := ok
  have origin : slotOrigin r q % r.alignment = 0 := by
    unfold slotOrigin
    dsimp only
    rw [Nat.add_mod, Nat.mod_mod, Nat.add_mod_mod]
    rw [Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt _ pos)), Nat.mod_self]
  have addr : slotAddr r q i = slotOrigin r q + i * r.stride := by
    simp [slotAddr, Transport.ZeroCopy.physicalByte, Transport.ZeroCopy.offset, Nat.succ_mul]
  rw [addr]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rw [Nat.add_mod, origin, Nat.zero_add, Nat.mod_mod]
    simp [Transport.Route.stride, ← Nat.mul_assoc]
  · exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  · rw [Nat.add_assoc, ← Nat.succ_mul]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ index) _) fit

theorem transform_disjoint (t : TargetParams) (src dst : Region) (n : Nat)
    (ok : disjointWriter t src dst n) :
    src.base + src.bytes ≤ dst.base ∨ dst.base + dst.bytes ≤ src.base := by
  simp only [disjointWriter, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ok.2.2.2.2

theorem clear_failed_grant (id : Binding) (xs : List UInt8) :
    finishGrant id id xs none false = List.replicate xs.length 0 := by simp [finishGrant]

#guard bank?.any fun b =>
  let id : Binding := ⟨b.origin, b.bank, 3, 1⟩
  let d : Drain := ⟨id,.send,1,0,[],none⟩
  (reserveCredit d id .send 1).any fun issued =>
    let (m, closing) := sealDrain issued
    let done := confirm closing id .send 1 true
    !drained closing m && drained done m && !drained { done with side := .receive } m &&
      (reserveCredit (confirm issued id .send 1 true) id .send 1).isNone &&
      !(drained (confirm closing id .receive 1 true) m)

#guard bank?.any fun b =>
  let id : Binding := ⟨b.origin, b.bank, 3, 1⟩
  let q : Reservation := ⟨id,(0,72),8,1,0,1,true⟩
  reserveRoute route q id 200 && !reserveRoute route { q with first := (0,71) } id 200 &&
    !reserveRoute route q { id with route := 4 } 200 &&
    !reserveRoute route { q with alignment := 6 } id 200 &&
    !reserveRoute route { q with retained := 1 } id 200

#guard bank?.any fun b =>
  let id : Binding := ⟨b.origin, b.bank, 3, 1⟩
  let q : Reservation := ⟨id,(0,72),16,1,0,1,true⟩
  let r := { route with alignment := 16, maxBytes := 16 }
  let q' := { q with first := (0,73), alignment := 8 }
  let r' := { route with slots := 4 }
  slotOrigin r q == 80 && slotAddr r q 1 == 96 &&
    [103,104,111].all (fun n => !reserveRoute r q id n) && reserveRoute r q id 112 &&
    !reserveRoute r' q' id 329 && reserveRoute r' q' id 336 &&
    !reserveRoute { r' with alignment := 16 } { q' with first := (0,72) } id 336

#guard let l : Listener := { generation := 3, work := [1,2] }
       let p := notify l 2 3
       let endState := retireListener p 3 true
       p.work == [2,3] && p.lag == 1 && !retireReady (retireListener endState 3 false) &&
         (pollOne [p,l] true).map (·.faults) == [0,1]

#guard bank?.any fun b =>
  let id : Binding := ⟨b.origin,b.bank,3,1⟩
  let q : Reservation := ⟨id,(0,72),8,1,0,1,true⟩
  let r := { route with slots := 4 }
  !reserveRoute r q id 256 && !reserveRoute r q id 327 && reserveRoute r q id 328 &&
    !reserveRoute r {q with senders := 4} id 328 &&
    !reserveRoute r {q with returns := 0} id 328 &&
    (Transport.admitRoute r {storage := .zeroCopy, backingBytes := 328}).any fun h =>
      let ch := ChannelState.mk id (h.route,h.capability) 7 none {} [] 0 1
      let (status, next) := offerSample ch id h 3 .normal
      status == .ok && next.port.queued.any (·.key.index == 3)

#guard let l := notify {generation := 3} 2 1
       let waiting := retireListener l 3 true
       let lost := notify l 0 2
       l.wake && lost.wake && lost.lag == 2 && !(notify {generation := 3} 0 1).wake &&
         [retireListener waiting 3 false, retireListener l 3 false, waiting].all fun closing =>
           acknowledge closing 3 == closing && [true,false].all fun failed =>
             (pollOne [closing] failed).any fun last =>
               last.wake && !retireReady last && !retireReady (acknowledge last 4) &&
                 retireReady (acknowledge last 3) && last.faults == (if failed then 1 else 0)

end UPProtocol.Platform
