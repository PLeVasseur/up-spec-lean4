import UPProtocol.Spec.Wires.Lease
import UPProtocol.Thm.Wires.Native

/-!
# Lease-limited interpretation, transmission and deadlines

## Main definitions
readField checks live generation and field identity. advance judges acceptance events.

## Main theorems
released_unreadable and exact_tie cover release and clock boundaries.

## up-spec References
* up-l1/wires/native/frame-return-and-examples.adoc (req~wire-native-view-lifetime~2)
* up-l1/wires/native/bounded-execution-and-deadlines.adoc
  (req~wire-native-deadline-acceptance-events~3)
-/

namespace UPProtocol.Wires.Native

open E2E

/-- Exact ties on both applicable clocks succeed. -/
theorem exact_tie (a b : Nat) :
    advance (.bounded ⟨a,some a⟩ (some ⟨b,some b⟩)) .accepted = .success := by
  simp [advance, Wait.live, timely, isWithinDeadline]

/-- A late operation cannot succeed, even with an unexpired wall TTL. -/
theorem late_expired (a b : Nat) (ttl : Option (Bound .wall)) (late : a < b) :
    advance (.bounded ⟨a,some b⟩ ttl) .accepted = .expired := by
  simp [advance,Wait.live,timely,isWithinDeadline,Nat.not_le.mpr late]

/-- Clock failure expires a bounded operation independently of an unrelated wake. -/
theorem clock_failure (a : Nat) (ttl : Option (Bound .wall)) :
    advance (.bounded ⟨a,none⟩ ttl) .wake = .expired := by
  simp [advance, Wait.live, timely]

/-- A cancellation commits `cancelled` exactly when the operation is still pending and
timely; otherwise the still-pending operation has already expired. -/
theorem cancellation (w : Wait) : advance w .cancel = .cancelled ↔ w.live = true := by
  cases h : w.live <;> simp [advance, h]

/-- A cancellation after the deadline (`t = 11 > D = 10`) is too late: the
operation expires. -/
theorem late_cancel_expires (a b : Nat) (ttl : Option (Bound .wall)) (late : a < b) :
    advance (.bounded ⟨a,some b⟩ ttl) .cancel = .expired := by
  simp [advance,Wait.live,timely,isWithinDeadline,Nat.not_le.mpr late]

/-- A cancellation observed with a failed deadline-clock read expires the operation. -/
theorem failed_read_cancel_expires (a : Nat) (ttl : Option (Bound .wall)) :
    advance (.bounded ⟨a,none⟩ ttl) .cancel = .expired := by
  simp [advance, Wait.live, timely]

/-- A timely cancellation, equality included, commits `cancelled`. -/
theorem timely_cancel (a : Nat) :
    advance (.bounded ⟨a,some a⟩ none) .cancel = .cancelled := by
  simp [advance, Wait.live, timely, isWithinDeadline]

/-- A wake that finds the operation still pending at exactly `t = D` commits
nothing. -/
theorem still_pending_at_deadline (a b : Nat) :
    advance (.bounded ⟨a,some a⟩ (some ⟨b,some b⟩)) .wake = .pending := by
  simp [advance, Wait.live, timely, isWithinDeadline]

/-- The first terminating event stands: no later event, cancellation included,
changes a committed outcome. -/
theorem settle_preserves (p : Progress) (w : Wait) (s : Signal) (done : p ≠ .pending) :
    settle p w s = p := by
  simp [settle, done]

/--  (`req~wire-native-deadline-acceptance-events~3`): a terminal send failure while
still pending and timely (`t ≤ D`, equality included) commits `failed`. -/
theorem send_failure_timely (a t : Nat) (ok : t ≤ a) :
    advance (.bounded ⟨a, some t⟩ none) .sendFailure = .failed ∧
    (advance (.bounded ⟨a, some t⟩ none) .sendFailure).isFailed = true := by
  simp [advance, Wait.live, timely, isWithinDeadline, ok, Progress.isFailed]

/-- a terminal send failure observed strictly after the deadline expires instead. -/
theorem late_send_failure_expires (a b : Nat) (ttl : Option (Bound .wall)) (late : a < b) :
    advance (.bounded ⟨a, some b⟩ ttl) .sendFailure = .expired := by
  simp [advance, Wait.live, timely, isWithinDeadline, Nat.not_le.mpr late]

/--  (`req~wire-native-deadline-acceptance-events~3`): awaited peer loss while pending
and timely (`t ≤ D`) commits `reportedLoss` (in the `failed` outcome class) immediately, rather
than waiting for expiry at `D`. -/
theorem peer_loss_timely (a t : Nat) (ok : t ≤ a) :
    advance (.bounded ⟨a, some t⟩ none) .peerLoss = .reportedLoss ∧
    (advance (.bounded ⟨a, some t⟩ none) .peerLoss).isFailed = true := by
  simp [advance, Wait.live, timely, isWithinDeadline, ok, Progress.isFailed]

/-- peer loss observed strictly after `D` or on a failed clock read expires. -/
theorem late_peer_loss_expires (a b : Nat) (ttl : Option (Bound .wall)) (late : a < b) :
    advance (.bounded ⟨a, some b⟩ ttl) .peerLoss = .expired ∧
    advance (.bounded ⟨a, none⟩ ttl) .peerLoss = .expired := by
  simp [advance, Wait.live, timely, isWithinDeadline, Nat.not_le.mpr late]

/-- once committed as `failed` or `reportedLoss`, no later acceptance, cancellation,
or timer event changes the committed failure outcome. -/
theorem failed_outcome_immutable (w : Wait) (s : Signal) :
    settle .failed w s = .failed ∧ settle .reportedLoss w s = .reportedLoss := by
  simp [settle]

variable {m : Mode} {a : Agreement} {f : Frame}

/-- Direct views require both sufficient writer integrity and bilateral level equality. -/
theorem direct_trust (t : Trust) (v : View m a f) (path : a.path = .direct t) :
    (∃ w, t.writerLevel = some w ∧ t.readerLevel ≤ w) ∧
    (t.bilateral = true → t.readerLevel = t.serviceLevel) := by
  have ok := v.allowed
  simp [permitted,path] at ok
  cases h : t.writerLevel <;> simp [h] at ok <;> grind

/-- A private destination cannot overlap any byte of the admitted source allocation. -/
theorem private_disjoint (v : View m a f) (d n : Nat) (priv b : Bool)
    (path : a.path = .copy d n priv b) :
    priv = true ∧ b = true ∧
    d ≠ f.base ∧ (d + n ≤ f.base ∨ f.base + f.capacity ≤ d) := by
  have ok := v.allowed
  simp [path,permitted] at ok
  exact ⟨ok.1.1,ok.1.2,ok.2.2.1,ok.2.2.2.2.2⟩

/-- A copy view is never backed by the null address. -/
theorem private_non_null (v : View m a f) (d n : Nat) (priv b : Bool)
    (path : a.path = .copy d n priv b) : d ≠ 0 := by
  have ok := v.allowed
  simp [path,permitted] at ok
  exact ok.2.1

/-- A caller-supplied later limit cannot make a late native reply readable. -/
theorem late_no_view (c : Rpc.Client) (t : Rpc.Tenure) (a : Agreement) (f : Frame)
    (w : Wait) (n : Nat) (observed : wallReading w = some n) (late : c.deadline < n) :
    (borrow (.reply c t) a f w).loan = none := by
  have h := late_no_result c t a f n (fun _ => eventOK (.reply c t) w) late
  unfold borrow
  rw [← observed] at h
  dsimp only [assess]
  split
  · rfl
  · rename_i _ accepted
    rw [accepted] at h
    contradiction

/-- No successful read can outlive release, even during deferred cleanup. -/
theorem released_unreadable (v : View m a f) (l : Lease) (now : Bool)
    (name : List String) (i : Nat) : readField v (release l now) name i = none := by
  cases h : l.owner <;> cases now <;> simp [readField,release,Rpc.returnOwner,h,guard] <;> rfl

/-- Every live lease returns once and a second release changes nothing. -/
theorem return_once (l : Lease) (live : l.owner = .held) (again : Bool) :
    (release l true).owner = .returned ∧ release (release l true) again = release l true := by
  simp [release,Rpc.returnOwner,live]

/-- A successful layout partition is the header span, the agreed layout's readable
field bytes at the value offset, and padding; together they cover the frame exactly. -/
theorem layout_partition_spec (a : Agreement) (h : Nat) (part : Partition)
    (ok : layoutPartition a h = some part) :
    part.wire = List.range h ∧
    (∃ fs, flatten [] 0 a.expected.size a.expected.layout = some fs ∧
      part.fields = (readable fs).map (offset a h + ·)) ∧
    (part.wire ++ part.fields ++ part.padding).mergeSort = List.range (extent a h) := by
  unfold layoutPartition at ok
  cases hf : flatten [] 0 a.expected.size a.expected.layout with
  | none => simp [hf] at ok
  | some fs =>
    simp only [hf, Option.bind_eq_bind, Option.bind_some, guard] at ok
    split at ok
    · rename_i cover
      simp only [Option.pure_def, Option.bind_some, Option.some.injEq] at ok
      subst ok
      exact ⟨rfl, ⟨fs, rfl, rfl⟩, cover⟩
    · simp [failure] at ok

/-- The three byte sets of a successful layout partition are pairwise disjoint. -/
theorem layout_partition_disjoint (a : Agreement) (h : Nat) (part : Partition)
    (ok : layoutPartition a h = some part) :
    (part.wire ++ part.fields ++ part.padding).Nodup := by
  have cover := (layout_partition_spec a h part ok).2.2
  have perm := List.mergeSort_perm (part.wire ++ part.fields ++ part.padding)
    (fun x y => decide (x ≤ y))
  rw [cover] at perm
  exact perm.nodup_iff.mp List.nodup_range

/-- Only a write of exactly the layout partition of an `extent a h` grant produces
sendable storage, and the initialized state retains that partition. -/
theorem write_complete (tx out : Tx) (a : Agreement) (h : Nat) (bs : Bytes)
    (ok : writeOnce tx a h bs = some out) :
    ∃ path part, out = .initialized path bs part ∧ layoutPartition a h = some part ∧
      bs.length = extent a h := by
  cases tx with
  | granted path n =>
    unfold writeOnce at ok
    cases hp : layoutPartition a h with
    | none => simp [hp] at ok
    | some part =>
      simp only [hp, Option.bind_eq_bind, Option.bind_some, guard] at ok
      split at ok
      · rename_i size
        simp only [Option.pure_def, Option.bind_some, Option.some.injEq] at ok
        exact ⟨path, part, ok.symm, rfl, size.1.trans size.2⟩
      · simp [failure] at ok
  | _ => simp [writeOnce] at ok

/-- Sending consumes the writable token, limiting each transfer to one copy at most. -/
theorem send_consumes (tx next : Tx) (ok : transmit tx = some next) :
    (∃ n ≤ 1, next = .sent n) ∧ transmit next = none ∧ abandon next = none := by
  cases tx <;> simp [transmit] at ok
  rename_i path _ _
  cases path <;> try simp at ok
  all_goals
    try replace ok := ok.2
    subst next
    simp [transmit,abandon]

/-- A returned typed word uses exactly the selected leaf and the current live generation. -/
theorem field_interpretation (v : View m a f) (l : Lease) (name : List String) (i : Nat)
    (out : Word) (ok : readField v l name i = some out) :
    l.owner = .held ∧ l.identity = key f a.path ∧
    ∃ fields leaf, flatten [] 0 a.expected.size a.expected.layout = some fields ∧
      leaf ∈ fields ∧ leaf.path = name ∧ out.kind = leaf.kind ∧
      (i+1) * width leaf.kind ≤ leaf.range.size ∧
      let pos := offset a (header m) + leaf.range.offset + i * width leaf.kind
      let bs := (l.bytes.drop pos).take (width leaf.kind)
      pos + width leaf.kind ≤ l.bytes.length ∧
      out.bits = if a.expected.littleEndian then readLE bs else readBE bs := by
  unfold readField at ok
  simp only [bind, Option.bind_eq_some_iff, guard, pure, failure] at ok
  obtain ⟨_,live,fields,fs,leaf,found,_,inside,_,room,result⟩ := ok
  split at live
  · rename_i checks
    split at inside
    · split at room
      · cases result
        have matchPath := List.find?_some found
        exact ⟨checks.1,checks.2.1,fields,leaf,fs,List.mem_of_find?_eq_some found,
          of_decide_eq_true matchPath,rfl,‹_›,‹_›,rfl⟩
      · contradiction
    · contradiction
  · contradiction

/-- Neither matching bytes nor generation authorize a second allocation. -/
theorem different_owner (v : View m a f) (l : Lease) (name : List String) (i : Nat)
    (other : l.identity.base ≠ f.base ∨ l.identity.generation ≠ f.generation) :
    readField v l name i = none := by
  cases ok : readField v l name i with
  | none => rfl
  | some out =>
    have same := (field_interpretation v l name i out ok).2.1
    simp [same,key] at other

/-- Releasing a key in `LeaseStore` revokes all subsequent reads through the store,
eliminating reliance on linear handle discipline alone. -/
theorem store_release_revokes_read (store : LeaseStore) (v : View m a f) (k : Key)
    (immediate : Bool) (name : List String) (i : Nat) :
    readInStore (releaseInStore store k immediate) v k name i = none := by
  unfold readInStore releaseInStore
  cases hs : store k with
  | none => simp
  | some l =>
    simp only [ite_true, Option.map_some, Bind.bind, Option.bind]
    exact released_unreadable v l immediate name i

/-- In any reachable transmit history, `.initialized` arises only from a
write of an `extent a h` grant whose retained partition is the layout partition: the header
span, the agreed layout's field bytes and padding, disjoint and covering every byte. -/
theorem reachable_initialized_from_write (p : Transport) (bs : Bytes) (part : Partition)
    (hr : TxReachable (.initialized p bs part)) :
    ∃ a h, layoutPartition a h = some part ∧ bs.length = extent a h ∧
      part.wire = List.range h ∧
      (part.wire ++ part.fields ++ part.padding).Nodup ∧
      (part.wire ++ part.fields ++ part.padding).mergeSort = List.range bs.length := by
  cases hr with
  | @step tx0 _ _ hstep =>
    cases hstep with
    | @init _ _ a h _ ok =>
      obtain ⟨_, part', hout, hp, size⟩ := write_complete _ _ a h _ ok
      cases hout
      have spec := layout_partition_spec a h part hp
      exact ⟨a, h, hp, size, spec.1, layout_partition_disjoint a h part hp,
        by rw [size]; exact spec.2.2⟩
    | send ok =>
      have ⟨⟨_, _, hEq⟩, _⟩ := send_consumes _ _ ok
      cases hEq
    | cancel ok =>
      cases ‹Tx› <;> simp [abandon] at ok

/-- Initialization precedes send: every transition into a sent state consumes an
initialized write. -/
theorem sent_after_initialized (tx : Tx) (k : Nat) (st : TxStep tx (.sent k)) :
    ∃ p bs part, tx = .initialized p bs part := by
  cases st with
  | init ok =>
    obtain ⟨_, _, hout, _⟩ := write_complete _ _ _ _ _ ok
    cases hout
  | send ok =>
    cases tx with
    | initialized p bs part => exact ⟨p, bs, part, rfl⟩
    | _ => simp [transmit] at ok
  | cancel ok =>
    cases tx <;> simp [abandon] at ok

/-- A key is revoked when the store holds a lease there that is no longer live. -/
def Revoked (store : LeaseStore) (k : Key) : Prop :=
  ∃ l, store k = some l ∧ l.owner ≠ .held

/-- Releasing an occupied key revokes it. -/
theorem release_revokes (store : LeaseStore) (k : Key) (immediate : Bool)
    (occupied : (store k).isSome) : Revoked (releaseInStore store k immediate) k := by
  cases hs : store k with
  | none => simp [hs] at occupied
  | some l =>
    refine ⟨release l immediate, by simp [releaseInStore, hs], ?_⟩
    cases h : l.owner <;> cases immediate <;> simp [release, Rpc.returnOwner, h]

/-- A revoked key stays revoked under any install, including a reinstall of the stale
handle at the same key. -/
theorem install_keeps_revoked (store : LeaseStore) (l : Lease) (k : Key)
    (r : Revoked store k) : Revoked (installLease store l) k := by
  obtain ⟨old, hk, dead⟩ := r
  unfold installLease
  cases hs : store l.identity with
  | none =>
    have : k ≠ l.identity := by intro e; rw [e] at hk; rw [hk] at hs; simp at hs
    exact ⟨old, by simp [this, hk], dead⟩
  | some _ => exact ⟨old, hk, dead⟩

/-- A revoked key stays revoked under any release. -/
theorem release_keeps_revoked (store : LeaseStore) (k' k : Key) (immediate : Bool)
    (r : Revoked store k) : Revoked (releaseInStore store k' immediate) k := by
  obtain ⟨old, hk, dead⟩ := r
  by_cases e : k = k'
  · subst e
    refine ⟨release old immediate, by simp [releaseInStore, hk], ?_⟩
    cases h : old.owner <;> cases immediate <;> simp_all [release, Rpc.returnOwner]
  · exact ⟨old, by simp [releaseInStore, e, hk], dead⟩

/-- No read succeeds through a revoked key. -/
theorem revoked_unreadable (store : LeaseStore) (v : View m a f) (k : Key)
    (name : List String) (i : Nat) (r : Revoked store k) :
    readInStore store v k name i = none := by
  obtain ⟨l, hk, dead⟩ := r
  simp only [readInStore, hk, Option.bind_eq_bind, Option.bind_some]
  cases h : l.owner
  · exact absurd h dead
  all_goals simp [readField, h, guard]

end UPProtocol.Wires.Native
