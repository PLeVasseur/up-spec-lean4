import UPProtocol.Spec.Wires.Lease
import UPProtocol.Thm.Wires.Native

/-!
# Lease-limited interpretation, transmission and deadlines

## Main definitions
readField checks live generation and field identity. advance judges acceptance events.

## Main theorems
released_unreadable and exact_tie cover release and clock boundaries.

## up-spec References
* up-l1/wires/native/frame-return-and-examples.adoc (req~wire-native-view-lifetime~1)
* up-l1/wires/native/bounded-execution-and-deadlines.adoc
  (req~wire-native-deadline-acceptance-events~1)
-/

namespace UPProtocol.Wires.Native

open E2E

/-- Exact ties on both applicable clocks succeed. -/
theorem exact_tie (a b : Nat) :
    advance (.bounded ⟨a,some a⟩ (some ⟨b,some b⟩)) .accepted = .success := by
  simp [advance, timely, isWithinDeadline]

/-- A late operation cannot succeed, even with an unexpired wall TTL. -/
theorem late_expired (a b : Nat) (ttl : Option (Bound .wall)) (late : a < b) :
    advance (.bounded ⟨a,some b⟩ ttl) .accepted = .expired := by
  simp [advance,timely,isWithinDeadline,Nat.not_le.mpr late]

/-- Clock failure expires a bounded operation independently of an unrelated wake. -/
theorem clock_failure (a : Nat) (ttl : Option (Bound .wall)) :
    advance (.bounded ⟨a,none⟩ ttl) .wake = .expired := rfl

/-- Cancellation wins for a cancellation event even when no clock read succeeds. -/
theorem cancellation (w : Wait) : advance w .cancel = .cancelled := rfl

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
  exact ⟨ok.1.1,ok.1.2,ok.2.1,ok.2.2.2.2⟩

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

/-- Only a complete initialization of every byte can produce sendable storage. -/
theorem write_complete (tx out : Tx) (bs : Bytes) (fields wire pad : List Nat)
    (ok : writeOnce tx bs fields wire pad = some out) :
    (fields ++ wire ++ pad).mergeSort = List.range bs.length := by
  cases tx <;> simp [writeOnce,guard] at ok
  split at ok
  · grind
  · contradiction

/-- Sending consumes the writable token, limiting each transfer to one copy at most. -/
theorem send_consumes (tx next : Tx) (ok : transmit tx = some next) :
    (∃ n ≤ 1, next = .sent n) ∧ transmit next = none ∧ abandon next = none := by
  cases tx <;> simp [transmit] at ok
  rename_i path _
  cases path <;> simp at ok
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

end UPProtocol.Wires.Native
