import UPProtocol.Spec.Transport.Adapter
import UPProtocol.Spec.Transport.Owned
import UPProtocol.Spec.Transport.ZeroCopy

/-!
# Route admission, crossing and Owned custody

## Main definitions

* `prepare`, `setup`, `admitRoute`, `ready`, `consume`, `readFrame`.
* `Offer`, `Ledger`, `deposit`, `supports`, `reasons`, `cross`.
* `Port`, `plan`, `publish`, `control`, `teardown`, `takeNext`, `drop`, `cleanup`.
* `Arena`, `allocate`, `send`, `receive`, `replacePayload`, `release`, `typedSend`, `readHeld`.

## Main theorems

* `unsupported_first`, `refused_setup`, `consumption_freezes`, `opaque_forward`.
* `bypass_unchanged`, `loss_preserved`.
* `library_lookup_first`, `in_sink_refused`, `closed_receive`.
* `copy_events`, `consume_once`, `mutation_isolated`, `release_final`.

## up-spec References

* `up-l1/bindings/common.adoc`
  * `req~binding-lending-initialized-extent~1`
  * `req~binding-lending-handoff-waits-binding-fact~1`
* `up-l1/utransport-owned/wire-formats-and-library-duties.adoc`
  * `req~sdk-owned-frame-wire-forward-no-decode~1`
* `safety/requirements/up-rust/up-l1/bindings/interface/binding-scope-and-qos.adoc`
  * `req~ssr-binding-setting-refused-in-preparation~1`
* `up-l1/payload-paths/classic-coexistence-and-crossings.adoc`
  * `req~sdk-owned-frame-adapter~1`
  * `req~sdk-owned-frame-adapter-crossing-ownership-stated~1`
  * `req~sdk-owned-frame-adapter-loss-not-delivery~1`
* `up-l1/payload-paths/crossing-refusals-and-route-forms.adoc`
  * `req~sdk-owned-frame-adapter-native-refused~1`
* `up-l1/utransport-owned/receive-and-teardown.adoc`
  * `req~utransport-owned-pull-least-recent~1`
  * `req~utransport-owned-push-activate-repeat-refused~1`
  * `req~utransport-owned-unknown-route-activate-not-found~1`
  * `req~utransport-owned-receive-one-copy~1`
* `up-l1/utransport-zerocopy/overview-slots-and-send.adoc`
  * `req~utransport-zerocopy-send-multi-receiver-overflow~1`
* `up-l1/utransport-owned/overview-and-send.adoc`
  * `req~utransport-owned-send-one-copy~1`
  * `req~utransport-owned-send-no-access-after~1`
-/

namespace UPProtocol.Transport

/-- A named unsupported setting outranks every environmental backing failure. -/
theorem unsupported_first (r : Route) (c : Capability) (why : Setting)
    (bad : unsupported r c = some why) :
    prepare r c = some ⟨r.number,.invalidArgument,why⟩ := by simp [prepare, bad]

/-- Setup errors cannot issue an admitted handle. -/
theorem refused_setup (r : Route) (c : Capability) (d : Diagnosis)
    (bad : setup r c = some d) : admitRoute r c = none := by
  simp [admitRoute, bad]

/-- Even an inspection freezes all subsequent library and complement writes. -/
theorem consumption_freezes (h : Handle) (s t : Sample) (p : Path)
    (ok : consume h s p = some t) (m : Message) (o : Origin) (xs : List Nat) :
    t.write m o = none ∧ t.fill h xs = none := by
  unfold consume at ok
  split at ok <;> simp at ok
  subst t
  simp [Sample.write, Sample.fill]

/-- Opaque forwarding cannot invoke the route decoder. -/
theorem opaque_forward (h : Handle) (m : Message) (codec : Bytes → Option Bytes)
    (ok : h.route.accepts m) : readFrame h m false codec = ⟨.ok,0,some m⟩ := by
  simp [readFrame, ok]

/-- Absent payload is rejected before any codec invocation. -/
theorem absent_read (h : Handle) (m : Message) (codec : Bytes → Option Bytes)
    (empty : m.payload = none) : readFrame h m true codec = ⟨.invalidArgument,0,none⟩ := by
  simp [readFrame, empty]

/-- A caller bypassing an adapter pays nothing and keeps the same ledger. -/
theorem bypass_unchanged (h : Handle) (a : Adapter.Ledger) (id : Nat) (ev : Adapter.Outcome) :
    Adapter.cross h a id none ev = (.bypass,a) := by rfl

/-- A selected adapter cannot hide a downstream loss behind a success. -/
theorem loss_preserved (h : Handle) (a : Adapter.Ledger) (id : Nat)
    (xs : List Adapter.Offer) (d : Adapter.Direction) (m : Message) (why : String)
    (owner : a.live.lookup id = some (d,m)) (ok : Adapter.reasons h d m xs = []) :
    (Adapter.cross h a id (some xs) (.lost why)).1 = .downstream (.lost why) none ∧
      (Adapter.cross h a id (some xs) (.lost why)).2.live.lookup id = none := by
  simp [Adapter.cross, owner, ok, List.lookup_eq_none_iff]
  grind

/-- Missing direct controls on a pull-only binding use the optional W637 convention. -/
theorem unsupported_controls :
    unknown .binding false .activate = .unimplemented ∧
    unknown .binding false .detach = .unimplemented := by decide

/-- Library lookup settles the result for every missing handle. -/
theorem library_lookup_first (push : Bool) :
    unknown .library push .activate = .notFound ∧
    unknown .library push .detach = .notFound := by simp [unknown]

/-- Invalid receiver IDs and middleware faults cannot impersonate a stale route. -/
theorem not_found_closed (h : Handle) (s : Port) (i : Nat) (push : Bool) (ev : Signal)
    (missing : takeNext h s i push ev .library = .error .notFound) : s.closed = true := by
  cases closed : s.closed with
  | true => rfl
  | false =>
    simp [takeNext, closed] at missing
    repeat' first | split at missing | cases missing
    all_goals cases ev <;> cases missing

/-- The transport-level self-call refusal tears down zero routes. -/
theorem in_sink_refused (ports : List Port) (c : Callback) :
    teardown ports (some c) = (some .failedPrecondition,ports) := by simp [teardown]

/-- For either storage model post-close callbacks and supported pulls are impossible. -/
theorem closed_receive (h : Handle) (s : Port) (i : Nat) (push : Bool) (ev : Signal) :
    takeNext h s.close i push ev .library = .error .notFound := by
  rfl

namespace Owned

/-- Filtering one arena block does not change lookup at another index. -/
theorem lookup_other (xs : List (Nat × Block)) (i j : Nat) (ne : i ≠ j) :
    (xs.filter (·.1 != i)).lookup j = xs.lookup j := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨k,v⟩
    by_cases eq : k = i
    · subst k
      simp [List.lookup_cons, beq_eq_false_iff_ne.mpr ne.symm, ih]
    · simp [List.lookup_cons, eq, ih]

/-- Mutating one private copy is unobservable through any other receiver handle. -/
theorem mutation_isolated (a b : Arena) (i j : Nat) (bs : Bytes) (ne : i ≠ j)
    (ok : replacePayload a i bs = some b) : read b j = read a j := by
  unfold replacePayload at ok
  split at ok <;> try contradiction
  split at ok <;> simp at ok
  subst b
  simp [read, erase, List.lookup_cons, beq_eq_false_iff_ne.mpr ne.symm, lookup_other _ i j ne]

/-- One invalidation removes all read authority at that index. -/
theorem erased_unreadable (a : Arena) (i : Nat) : read (erase a i) i = none := by
  have dead : (erase a i).live.lookup i = none := by
    simp [erase, List.lookup_eq_none_iff]
    grind
  simp [read, dead]

/-- Only a nonempty payload contributes one modeled byte-copy event. -/
theorem copy_events (a : Arena) (id : Nat) (m : Message) (b : Block) :
    (copyTo a id m b).copies.length =
      a.copies.length + (if m.bytes.isEmpty then 0 else 1) := by
  simp [copyTo]
  split <;> simp

/-- Consumption follows from transfer, independent of middleware queue occupancy. -/
theorem success_erases (h : Handle) (a : Arena) (id : Nat) (ev : Signal)
    (ok : (send h a id ev).1 = .ok) : (send h a id ev).2.live.lookup id = none := by
  unfold send at *
  split at ok <;> simp_all
  split at ok
  · split at ok
    · contradiction
    · split at ok
      · grind
      · simp at ok
        simp_all [collect, erase]
        grind
  · contradiction

/-- A missing sender cannot be consumed by any number of repeated calls. -/
theorem missing_stays_spent (h : Handle) (a : Arena) (id : Nat)
    (dead : a.live.lookup id = none) (es : List Signal) : UCode.ok ∉ attempts h id a es := by
  induction es with
  | nil => simp [attempts]
  | cons ev es ih =>
    simp [attempts, send, dead]
    split <;> simp [ih]

/-- Even after failures and retries the sender is successfully consumed at most once. -/
theorem consume_once (h : Handle) (id : Nat) (a : Arena) (es : List Signal) :
    ((attempts h id a es).filter (fun x => decide (x = .ok))).length ≤ 1 := by
  induction es generalizing a with
  | nil => simp [attempts]
  | cons e es ih =>
    by_cases ok : (send h a id e).1 = .ok
    · have dead := missing_stays_spent h _ id (success_erases h a id e ok) es
      have zero : (attempts h id (send h a id e).2 es).filter
          (fun x => decide (x = .ok)) = [] := by
        simp [List.filter_eq_nil_iff]
        grind
      simp [attempts, ok, zero]
    · simp [attempts, ok, ih]

/-- A successful release cannot be read or released again, even if it was the last ticket. -/
theorem release_final (h : Handle) (a b : Arena) (i : Nat) (ok : release h a i = some b) :
    read b i = none ∧ release h b i = none := by
  have dead : (erase a i).live.lookup i = none := by
    simp [erase, List.lookup_eq_none_iff]
    grind
  unfold release at ok
  split at ok <;> try contradiction
  simp [Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,_,_,_,rfl⟩ := ok
  simp [read, release, dead]

/-- An existing receiver block and its authority survive the sweep of unhanded work. -/
theorem receiver_survives (a : Arena) (id : Nat) (t : Ticket) (m : Message)
    (owner : a.live.lookup id = some (.receiver m t)) (held : t ∈ a.port.held) :
    read (collect { a with port := a.port.close }) id = some m := by
  obtain ⟨pre,post,eq,absent⟩ := List.lookup_eq_some_iff.mp owner
  let keep := fun (entry : Nat × Block) => match entry.2 with
    | .middleware _ => a.port.close.queued.any (·.key.index == entry.1)
    | _ => true
  have noneBefore : (pre.filter keep).lookup id = none := by
    apply List.lookup_eq_none_iff.mpr
    exact fun p hp => absent p (List.mem_filter.mp hp).1
  have retained : (a.live.filter keep).lookup id = some (.receiver m t) := by
    rw [eq, List.filter_append, List.lookup_append, noneBefore, List.filter_cons]
    simp [keep]
  change read { a with port := a.port.close, live := a.live.filter keep } id = some m
  simp [read, retained, Port.close, held, guard]

/-- A receiving allocation has a fresh index disjoint from the middleware copy's index. -/
theorem private_index (h : Handle) (a b : Arena) (i j : Nat) (push : Bool)
    (t : Ticket) (port : Port) (head : takeNext h a.port i push = .ok (some t,port))
    (received : receive h a i push = .ok (some j,b)) : t.key.index < j ∧ j = a.next := by
  simp [receive, head, Bind.bind, Except.bind] at received
  split at received <;> try contradiction
  split at received <;> try contradiction
  split at received <;> try contradiction
  cases received
  grind

/-- Any attempt to decode a released private frame invokes the decoder zero times. -/
theorem released_no_decode (h : Handle) (a b : Arena) (i : Nat)
    (ok : release h a i = some b) (codec : Bytes → Option Bytes) :
    (readHeld h b i true codec).calls = 0 := by
  simp [readHeld, (release_final h a b i ok).1]
  split <;> rfl

end Owned
end UPProtocol.Transport
