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

variable {m : Mode} {a : Agreement} {f : Frame} {path : Path}

/-- Direct views require both sufficient writer integrity and bilateral level equality. -/
theorem direct_trust (t : Trust) (v : View m a f (.direct t)) :
    (∃ w, t.writerLevel = some w ∧ t.readerLevel ≤ w) ∧
    (t.bilateral = true → t.readerLevel = t.serviceLevel) := by
  have ok := v.allowed
  simp [permitted] at ok
  cases h : t.writerLevel <;> simp [h] at ok <;> grind

/-- No successful read can outlive release, even during deferred cleanup. -/
theorem released_unreadable (v : View m a f path) (l : Lease) (now : Bool)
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
theorem field_interpretation (v : View m a f path) (l : Lease) (name : List String) (i : Nat)
    (out : Word) (ok : readField v l name i = some out) :
    l.owner = .held ∧ l.generation = f.generation ∧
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

end UPProtocol.Wires.Native
