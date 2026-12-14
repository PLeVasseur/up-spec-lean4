import UPProtocol.Spec.Transport.Adapter
import UPProtocol.Spec.Transport.Owned
import UPProtocol.Spec.Transport.ZeroCopy

/-!
# Route admission, crossing and Owned custody

## Main definitions

* `prepare`, `setup`, `admitRoute`, `ready`, `consume`, `readFrame`.
* `Offer`, `Ledger`, `deposit`, `supports`, `reasons`, `cross`.
* `Port`, `plan`, `publish`, `Port.barrier`, `control`, `teardown`, `takeNext`, `drop`, `cleanup`.
* `Arena`, `allocate`, `send`, `receive`, `replacePayload`, `release`, `typedSend`, `readHeld`,
  `pullScan`, `pullFirstAdmitted`.
* `releaseSender`, `routeKnown`, `CodecFailure.status`.

## Main theorems

* `unsupported_first`, `refused_setup`, `consumption_freezes`, `opaque_forward`.
* `bypass_unchanged`, `loss_preserved`.
* `library_lookup_first`, `in_sink_refused`, `closed_receive`.
* `outside_close_waits`, `closed_outside_close_waits`, `self_close_never_waits`,
  `outside_close_ok_quiescent`, `entry_points_share_barrier`.
* `pull_admitted_delivered`, `pull_skips_rejected_delivers_first_admitted`,
  `pull_early_stop_reports_code`, `pullScan_sufficient`, `pullFirstAdmitted_never_exhausted`.
* `copy_events`, `consume_once`, `mutation_isolated`, `release_final`.

## up-spec References

* `up-l1/bindings/common.adoc`
  * `req~binding-lending-initialized-extent~2`
  * `req~binding-lending-handoff-waits-binding-fact~2`
* `up-l1/utransport-owned/wire-formats-and-library-duties.adoc`
  * `req~sdk-owned-frame-wire-forward-no-decode~1`
  * `req~sdk-owned-frame-pull-admitted-frame-delivered~2`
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
  * `req~utransport-owned-teardown-waits-running~2`
  * `req~utransport-owned-teardown-from-sink~2`
  * `req~utransport-owned-teardown-repeat-noop~2`
* `up-l1/utransport-zerocopy/receive-and-teardown.adoc`
  * `req~utransport-zerocopy-teardown-waits-running~3`
  * `req~utransport-zerocopy-teardown-repeat-noop~3`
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
theorem opaque_forward (h : Handle) (m : Message) (codec : Decoder)
    (ok : h.route.accepts m) : readFrame h m false codec = ⟨.ok,0,some m⟩ := by
  simp [readFrame, ok]

/-- Absent payload is rejected before any codec invocation. -/
theorem absent_read (h : Handle) (m : Message) (codec : Decoder)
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

/-- Missing direct controls on a pull-only binding use the optional convention. -/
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
    (ok : release h a i = some b) (codec : Decoder) :
    (readHeld h b i true codec).calls = 0 := by
  simp [readHeld, (release_final h a b i ok).1]
  split <;> rfl

/-- A typed read reports the exact status of the decoder's failure reason. -/
theorem typed_read_status (h : Handle) (m : Message) (decode : Decoder) (f : CodecFailure)
    (ok : h.route.accepts m) (enc : m.encoding = some h.route.encoding)
    (present : m.payload ≠ none) (bad : decode m.bytes = .error f) :
    readFrame h m true decode = ⟨f.status, 1, none⟩ := by
  simp [readFrame, ok, enc, present, bad]

/-- A missing or foreign route is NotFound before any size check or codec call. -/
theorem typed_route_first (h : Handle) (a : Arena) (attrs : Message) (n : Nat) (codec : Encoder)
    (e : Signal) (unknown : routeKnown h a = false) :
    typedSend h a attrs n codec e = (.notFound,a) := by
  simp [typedSend, unknown]

/-- On a known route within bound, a codec failure reports its exact status and
leaves the arena unchanged, with no live allocation or copy. -/
theorem typed_codec_status (h : Handle) (a : Arena) (attrs : Message) (n : Nat) (codec : Encoder)
    (e : Signal) (f : CodecFailure) (known : routeKnown h a) (small : n ≤ h.route.maxBytes)
    (bad : codec n = .error f) : typedSend h a attrs n codec e = (f.status,a) := by
  simp [typedSend, known, Nat.not_lt.mpr small, bad]

/-- Erasing one index leaves the lookup of every other index unchanged. -/
private theorem lookup_erase_other (xs : List (Nat × Block)) (id j : Nat) (ne : j ≠ id) :
    (xs.filter (·.1 != id)).lookup j = xs.lookup j := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨k, v⟩ := x
    by_cases hk : k = id
    · subst hk
      have : (j == k) = false := by simpa using ne
      simp [List.filter, List.lookup, this, ih]
    · have keep : (k != id) = true := by simpa using hk
      simp only [List.filter, keep, List.lookup]
      split <;> simp_all

/-- A route-checked sender release is final, single use and copy free, and it leaves
every other block, the port and the index high-water mark unchanged. -/
theorem sender_release_final (h : Handle) (a b : Arena) (id : Nat)
    (ok : releaseSender h a id = some b) :
    b.live.lookup id = none ∧ releaseSender h b id = none ∧ b.copies = a.copies ∧
      b.next = a.next ∧ b.port = a.port ∧ ∀ j, j ≠ id → b.live.lookup j = a.live.lookup j := by
  have dead : (erase a id).live.lookup id = none := by
    simp [erase, List.lookup_eq_none_iff]
    grind
  unfold releaseSender at ok
  split at ok <;> try contradiction
  simp [Option.bind_eq_some_iff, guard] at ok
  obtain ⟨_, rfl⟩ := ok
  refine ⟨dead, by simp [releaseSender, dead], rfl, rfl, rfl, ?_⟩
  intro j ne
  exact lookup_erase_other a.live id j ne

/-- A live sender on its own route can always be abandoned, including after a
refused send attempt that left the arena unchanged. -/
theorem sender_release_available (h : Handle) (a : Arena) (id : Nat) (s : Sample)
    (live : a.live.lookup id = some (.sender s)) (bound : a.bound = some h.route) :
    releaseSender h a id = some (erase a id) := by
  simp [releaseSender, live, bound, guard]

/-- The receiver-only release never applies to a sender block. -/
theorem receiver_release_rejects_sender (h : Handle) (a : Arena) (id : Nat) (s : Sample)
    (live : a.live.lookup id = some (.sender s)) : release h a id = none := by
  simp [release, live]

/-- Filtering with a predicate that keeps the found entry preserves the lookup. -/
private theorem lookup_filter_keep (xs : List (Nat × Block)) (keep : Nat × Block → Bool)
    (id : Nat) (b : Block) (found : xs.lookup id = some b) (kept : keep (id, b) = true) :
    (xs.filter keep).lookup id = some b := by
  induction xs with
  | nil => cases found
  | cons x xs ih =>
    obtain ⟨k, v⟩ := x
    by_cases hk : id = k
    · subst hk
      simp [List.lookup] at found
      subst found
      simp [List.filter, kept]
    · have skip : (id == k) = false := by simpa using hk
      simp only [List.lookup, skip] at found
      simp only [List.filter]
      split
      · simp [List.lookup, skip, ih found]
      · exact ih found

/-- One binding control step leaves a held receiver block untouched. -/
theorem manage_preserves_receiver (h : Handle) (a : Arena) (cmd : Control)
    (caller : Option Callback) (id : Nat) (m : Message) (t : Ticket)
    (owner : a.live.lookup id = some (.receiver m t)) :
    (manage h a cmd caller).2.live.lookup id = some (.receiver m t) := by
  unfold manage
  split
  · exact owner
  · dsimp only
    split
    · exact lookup_filter_keep _ _ id _ owner rfl
    · exact owner

/-- Apply a history of binding control steps, including a self-close from the callback. -/
def bindingHistory (h : Handle) : Arena → List (Control × Option Callback) → Arena
  | a, [] => a
  | a, (cmd, caller) :: rest => bindingHistory h (manage h a cmd caller).2 rest

/-- Across every permitted binding history up to callback return, including the
callback closing its own route, a borrowed receiver block keeps the same message and ticket.
Only a client step such as `replacePayload` can change it. -/
theorem borrowed_stable (h : Handle) (a : Arena) (steps : List (Control × Option Callback))
    (id : Nat) (m : Message) (t : Ticket) (owner : a.live.lookup id = some (.receiver m t)) :
    (bindingHistory h a steps).live.lookup id = some (.receiver m t) := by
  induction steps generalizing a with
  | nil => exact owner
  | cons step rest ih =>
    obtain ⟨cmd, caller⟩ := step
    exact ih _ (manage_preserves_receiver h a cmd caller id m t owner)

end Owned
/-- A path whose Library subset names an index beyond the route's actual
producible extent is refused in preparation with FailedPrecondition, naming that path. -/
theorem unproducible_refused (r : Route) (c : Capability) (q : Requirement)
    (ok : unsupported r c = none) (backed : r.stride * r.slots ≤ c.backingBytes)
    (kept : r.paths.all fun p => p.complement.all c.complement.contains)
    (first : r.paths.find?
      (fun p => !(p.library.getD []).all (· < r.producibleExtent)) = some q) :
    prepare r c = some ⟨r.number, .failedPrecondition, .requiredExtent q.path⟩ := by
  have none_missing : r.paths.find? (fun p => !p.complement.all c.complement.contains) = none := by
    rw [List.find?_eq_none]
    intro p mem
    have := List.all_eq_true.mp kept p mem
    simp [this]
  simp [prepare, ok, Nat.not_lt.mpr backed, none_missing, first]

private theorem lookup_range (n i : Nat) (o : Origin) (lt : i < n) :
    ((List.range n).map (·, o)).lookup i = some o := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.lookup_append]
    by_cases h : i < k
    · simp [ih h]
    · have : i = k := by omega
      subst this
      have none : ((List.range i).map (·, o)).lookup i = none := by
        rw [List.lookup_eq_none_iff]
        simp only [List.mem_map, List.mem_range]
        intro a ha
        obtain ⟨b, hb, rfl⟩ := ha
        simp only [bne_iff_ne, ne_eq]
        omega
      simp [none]

/-- Generalized conditional byte readiness: on an admitted route, any message whose length is
at least the route's shortest `producibleExtent` yields a fully written, filled, unconsumed
sample ready for every selected path (covering both lengths of dual-extent native routes). -/
theorem admitted_realizable_ge (h : Handle) (m : Message) (o : Origin) (ob : o ≠ .binding)
    (full : h.route.producibleExtent ≤ m.bytes.length) (p : Requirement)
    (mem : p ∈ h.route.paths) :
    ready h.route ⟨m, none, (List.range m.bytes.length).map (·, o), h.capability.complement, []⟩
      p.path := by
  have adm := h.admitted
  simp only [setup] at adm
  have prep : prepare h.route h.capability = none := by
    cases hp : prepare h.route h.capability <;> simp_all
  have ok : unsupported h.route h.capability = none := by
    cases hu : unsupported h.route h.capability <;> simp_all [prepare]
  have notBacking : ¬ h.capability.backingBytes < h.route.stride * h.route.slots := by
    intro lt; simp [prepare, ok, lt] at prep
  have hm : h.route.paths.find?
      (fun p => !p.complement.all h.capability.complement.contains) = none := by
    cases hf : h.route.paths.find?
        (fun p => !p.complement.all h.capability.complement.contains) with
    | none => rfl
    | some q => simp [prepare, ok, notBacking, hf] at prep
  have hu : h.route.paths.find?
      (fun p => !(p.library.getD []).all (· < h.route.producibleExtent)) = none := by
    cases hf : h.route.paths.find?
        (fun p => !(p.library.getD []).all (· < h.route.producibleExtent)) with
    | none => rfl
    | some q => simp [prepare, ok, notBacking, hm, hf] at prep
  have keep := List.find?_eq_none.mp hm
  have inside := List.find?_eq_none.mp hu
  have init : ∀ i, i < m.bytes.length →
      initialized ⟨m, none, (List.range m.bytes.length).map (·, o), h.capability.complement, []⟩ i
      := by
    intro i lt
    simp [initialized, lookup_range _ _ _ lt, ob]
  simp only [ready, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp only [bne_iff_ne, ne_eq, Bool.or_eq_true, List.all_eq_true]
    right; intro i hi; simp at hi; exact init i (by simpa using hi)
  · have hp : p ∈ h.route.paths.filter (·.path == p.path) := List.mem_filter.mpr ⟨mem, by simp⟩
    cases hf : h.route.paths.filter (·.path == p.path) with
    | nil => simp [hf] at hp
    | cons _ _ => simp
  · intro q hq
    have qm := (List.mem_filter.mp hq).1
    refine ⟨?_, ?_⟩
    · intro i hi
      have lt : i < m.bytes.length := by
        cases hl : q.library with
        | none => simp [hl] at hi; simpa using hi
        | some l =>
          have h1 := inside q qm
          have h2 : l.all (· < h.route.producibleExtent) = true := by simpa [hl] using h1
          have h3 := List.all_eq_true.mp h2 i (by simpa [hl] using hi)
          have h4 : i < h.route.producibleExtent := by simpa using h3
          exact Nat.lt_of_lt_of_le h4 full
      exact init i lt
    · intro i hi
      have h1 : q.complement.all h.capability.complement.contains = true := by
        simpa using keep q qm
      simpa using List.all_eq_true.mp h1 i hi

/-- Conditional byte readiness (not route realizability): on an admitted route, IF a message of
the route's producible extent exists, a fully written, filled, unconsumed sample of it is ready for
every selected path. This says nothing about whether any message is accepted by the route; see
`method_source_sinkless_unrealizable` and `topic_route_realizable`. -/
theorem admitted_realizable (h : Handle) (m : Message) (o : Origin) (ob : o ≠ .binding)
    (full : m.bytes.length = h.route.producibleExtent) (p : Requirement)
    (mem : p ∈ h.route.paths) :
    ready h.route ⟨m, none, (List.range m.bytes.length).map (·, o), h.capability.complement, []⟩
      p.path :=
  admitted_realizable_ge h m o ob (by rw [full]; exact Nat.le_refl _) p mem

/-- Operational reachability from `Owned.allocate`: on any admitted Owned native
route (single-extent or dual-extent), EVERY route-accepted message allocates a live sender
sample that is ready for every selected path (including `.send`), so `consume h s .send`
always succeeds for every permitted initialized extent. -/
theorem owned_native_allocate_send_ready (h : Handle) (m : Message) (id size align : Nat)
    (hOwn : h.route.storage = .owned) (hNat : h.route.wire = .native id size align)
    (hAcc : h.route.accepts m = true) :
    ∃ (n : Nat) (a : Owned.Arena) (s : Sample),
      Owned.allocate h {} m = some (n, a) ∧
      a.live.lookup n = some (.sender s) ∧
      (∀ p ∈ h.route.paths, ready h.route s p.path = true) ∧
      (consume h s .send).isSome = true := by
  have hExtValid :
      h.route.effectiveExtents.validFor h.route.maxBytes h.route.zeroLength = true ∧
      h.route.effectiveExtents ≠ .bounded := by
    have adm := h.admitted
    unfold setup at adm
    cases hp : prepare h.route h.capability with
    | some _ => simp [hp] at adm
    | none =>
      simp only [hp, Option.orElse_none] at adm
      split at adm; · simp at adm
      split at adm; · simp at adm
      split at adm; · simp at adm
      simp only [hNat] at adm
      cases he : h.route.effectiveExtents with
      | bounded =>
        simp [he] at adm
      | single exact =>
        simp only [he, Bool.or_eq_true, Bool.not_eq_true'] at adm
        split at adm; · simp at adm
        rename_i hCond
        have hvf : (Extents.single exact).validFor h.route.maxBytes h.route.zeroLength = true := by
          cases hv : (Extents.single exact).validFor h.route.maxBytes h.route.zeroLength with
          | true => rfl
          | false => simp [hv] at hCond
        exact ⟨hvf, by intro hB; cases hB⟩
      | dual lo hi =>
        simp only [he, Bool.or_eq_true, Bool.not_eq_true'] at adm
        split at adm; · simp at adm
        rename_i hCond
        have hvf : (Extents.dual lo hi).validFor h.route.maxBytes h.route.zeroLength = true := by
          cases hv : (Extents.dual lo hi).validFor h.route.maxBytes h.route.zeroLength with
          | true => rfl
          | false => simp [hv] at hCond
        exact ⟨hvf, by intro hB; cases hB⟩
  have hLen : h.route.producibleExtent ≤ m.bytes.length := by
    simp only [Route.accepts, hNat, Bool.and_eq_true] at hAcc
    have hAdmExt := hAcc.1.1.2
    simp only [Route.producibleExtent, hOwn, hNat]
    cases he : h.route.effectiveExtents with
    | bounded => exact absurd he hExtValid.2
    | single exact =>
      simp only [Extents.admits, he, Bool.and_eq_true, beq_iff_eq] at hAdmExt
      simp only [Extents.shortest, hAdmExt.2]
      exact Nat.le_refl _
    | dual lo hi =>
      have hV := hExtValid.1
      simp only [Extents.validFor, he, Bool.and_eq_true, decide_eq_true_eq] at hV
      simp only [Extents.admits, he, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hAdmExt
      simp only [Extents.shortest]
      rcases hAdmExt.2 with rfl | rfl
      · exact Nat.le_refl _
      · exact hV.1.1
  have hFillAll : h.capability.complement.all h.capability.complement.contains = true := by
    rw [List.all_eq_true]
    intro x hx
    exact List.contains_iff_mem.mpr hx
  have hHasSend : ∃ p ∈ h.route.paths, p.path = .send := by
    have adm := h.admitted
    unfold setup at adm
    cases hp : prepare h.route h.capability with
    | some _ => simp [hp] at adm
    | none =>
      simp only [hp, Option.orElse_none] at adm
      split at adm
      · simp at adm
      · rename_i hnot
        simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hnot
        have hAny : h.route.paths.any (·.path == .send) = true := by
          cases ha : h.route.paths.any (·.path == .send) <;> simp_all
        obtain ⟨p, hpMem, hpEq⟩ := List.any_eq_true.mp hAny
        exact ⟨p, hpMem, beq_iff_eq.mp hpEq⟩
  let s : Sample := ⟨m, none, (List.range m.bytes.length).map (·, Origin.fields),
    h.capability.complement, []⟩
  have hReady : ∀ p ∈ h.route.paths, ready h.route s p.path = true :=
    fun p hp => admitted_realizable_ge h m Origin.fields (by decide) hLen p hp
  have hSendReady : ready h.route s .send = true := by
    obtain ⟨p, hpMem, hpEq⟩ := hHasSend
    simpa [hpEq] using hReady p hpMem
  refine ⟨0, { bound := some h.route, next := 1, live := [(0, .sender s)] }, s, ?_, rfl,
    hReady, ?_⟩
  · have hWireNe : (h.route.wire == .serialized) = false := by simp [hNat]
    simp [Owned.allocate, guard, hOwn, hAcc, Sample.write, Sample.fill, hFillAll, hWireNe, s]
  · simp [consume, hSendReady]

/-- Dual-extent Owned native allocation witness: on an admitted dual-extent `(48, 64)` Owned
native route with a path requirement on bytes `[0, 47]`, BOTH length-48 and length-64
accepted messages allocate and satisfy `ready` and `consume` for `.send` and `.inspect`,
while a path requirement at byte `48` (outside the shortest extent `48`) is refused at
`prepare` with `.requiredExtent`. -/
theorem dual_extent_owned_allocate_both_lengths :
    let src : Uri := ⟨"ecu2", 0x200, 1, 1, 1⟩
    let reply : Uri := ⟨"ecu1", 0x100, 1, 1, 0⟩
    let rt : Route :=
      { number := 42, source := src, sink := some reply, storage := .owned,
        wire := .native 9 16 8, maxBytes := 64, alignment := 8, zeroLength := false,
        extents := some (.dual 48 64),
        paths := [⟨.send, [], none⟩, ⟨.inspect, [], some [0, 47]⟩] }
    let badRt : Route := { rt with paths := [⟨.send, [], none⟩, ⟨.inspect, [], some [48]⟩] }
    let cap : Capability :=
      { storage := .owned, maxBytes := 64, alignment := 8, zeroLength := false,
        backingBytes := 1024, layouts := [9] }
    let h : Handle := ⟨rt, cap, by decide⟩
    let id : Id := ⟨0x03E87000, 0x8000000000000001⟩
    let mShort : Message :=
      { id := id, kind := .response, source := src, sink := some reply, requestId := some id,
        encoding := some 0, payload := some (List.replicate 48 0) }
    let mLong : Message :=
      { id := id, kind := .response, source := src, sink := some reply, requestId := some id,
        encoding := some 0, payload := some (List.replicate 64 0) }
    prepare badRt cap = some ⟨42, .failedPrecondition, .requiredExtent .inspect⟩ ∧
    rt.producibleExtent = 48 ∧
    (Owned.allocate h {} mShort).isSome = true ∧
    (Owned.allocate h {} mLong).isSome = true := by
  decide +kernel

/-- (`req~sdk-owned-frame-pull-admitted-frame-delivered~2`): when a nonblocking pull
attempt dequeues a frame that passes Library receive checks (`accepts m = true`), the attempt
ends with that frame as its frame outcome (`some id`), delivering `m` and never returning empty. -/
theorem pull_admitted_delivered (h : Handle) (a a1 : Owned.Arena) (i id : Nat)
    (accepts : Message → Bool) (m : Message) (fuel : Nat)
    (hRecv : Owned.receive h a i false .normal = .ok (some id, a1))
    (hRead : Owned.read a1 id = some m) (hAccepts : accepts m = true) :
    Owned.pullScan h a i accepts .normal (fuel + 1) = .ok (some id, a1) := by
  simp [Owned.pullScan, hRecv, hRead, hAccepts, bind, Except.bind, pure, Except.pure]

/-- (`req~sdk-owned-frame-pull-admitted-frame-delivered~2`): if the head pull-dequeued
frame fails Library receive checks (`accepts m1 = false`) and is followed by an admitted frame,
the scan releases the rejected head frame once and delivers the first admitted frame. -/
theorem pull_skips_rejected_delivers_first_admitted (h : Handle) (a a1 a2 a3 : Owned.Arena)
    (i id1 id2 : Nat) (accepts : Message → Bool) (m1 m2 : Message) (fuel : Nat)
    (hRecv1 : Owned.receive h a i false .normal = .ok (some id1, a1))
    (hRead1 : Owned.read a1 id1 = some m1) (hRej1 : accepts m1 = false)
    (hRel1 : Owned.release h a1 id1 = some a2)
    (hRecv2 : Owned.receive h a2 i false .normal = .ok (some id2, a3))
    (hRead2 : Owned.read a3 id2 = some m2) (hAcc2 : accepts m2 = true) :
    Owned.pullScan h a i accepts .normal (fuel + 2) = .ok (some id2, a3) := by
  simp [Owned.pullScan, hRecv1, hRead1, hRej1, hRel1, hRecv2, hRead2, hAcc2,
    bind, Except.bind, pure, Except.pure]

/-- An explicit early stop is reported with a `UCode`, never as the empty outcome: a zero
examination budget ends the scan with `UCode.ResourceExhausted` and takes no frame. -/
theorem pull_early_stop_reports_code (h : Handle) (a : Owned.Arena) (i : Nat)
    (accepts : Message → Bool) (event : Signal) :
    Owned.pullScan h a i accepts event 0 = .error .resourceExhausted := rfl

private theorem takeNext_shrinks (h : Handle) (s s' : Port) (i : Nat) (push : Bool) (ev : Signal)
    (b : Boundary) (t : Ticket) (ok : takeNext h s i push ev b = .ok (some t, s')) :
    s'.queued.length + 1 = s.queued.length := by
  simp only [takeNext] at ok
  split at ok; · cases ok
  split at ok; · cases ok
  split at ok; · cases ok
  split at ok; · cases ok
  split at ok; · cases ok
  split at ok; · cases ok
  split at ok; · cases ok
  split at ok
  · cases ok
  · rename_i t0 hd
    simp only [Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at ok
    obtain ⟨rfl, rfl⟩ := ok
    have mem : t0 ∈ s.queued := (List.mem_filter.mp (List.mem_of_head? hd)).1
    have := List.length_erase_of_mem mem
    have pos := List.length_pos_of_mem mem
    simp only [this]
    omega

private theorem takeNext_code (h : Handle) (s : Port) (i : Nat) (push : Bool) (ev : Signal)
    (b : Boundary) (c : UCode) (bad : takeNext h s i push ev b = .error c) :
    c ≠ .resourceExhausted := by
  simp only [takeNext] at bad
  split at bad; · cases bad; decide
  split at bad; · cases bad; decide
  split at bad; · cases bad; decide
  split at bad; · cases bad; decide
  split at bad; · cases bad; decide
  split at bad; · cases bad; decide
  split at bad; · cases bad; cases ev <;> decide
  split at bad <;> cases bad

private theorem receive_shrinks (h : Handle) (a a1 : Owned.Arena) (i id : Nat) (ev : Signal)
    (ok : Owned.receive h a i false ev = .ok (some id, a1)) :
    a1.port.queued.length + 1 = a.port.queued.length := by
  simp only [Owned.receive, bind, Except.bind, pure, Except.pure] at ok
  split at ok; · cases ok
  split at ok
  · cases ok
  · rename_i tp hTake
    obtain ⟨t, p⟩ := tp
    cases t with
    | none => cases ok
    | some ticket =>
      dsimp only at ok
      split at ok
      · rename_i blk hl
        split at ok
        · cases ok
        · simp only [Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at ok
          obtain ⟨_, rfl⟩ := ok
          simpa [Owned.collect, Owned.copyTo] using takeNext_shrinks _ _ _ _ _ _ _ _ hTake
      · cases ok

private theorem receive_code (h : Handle) (a : Owned.Arena) (i : Nat) (ev : Signal) (c : UCode)
    (bad : Owned.receive h a i false ev = .error c) : c ≠ .resourceExhausted := by
  simp only [Owned.receive, bind, Except.bind, pure, Except.pure] at bad
  split at bad; · cases bad; decide
  split at bad
  · rename_i e hTake; cases bad; exact takeNext_code _ _ _ _ _ _ _ hTake
  · rename_i tp _
    obtain ⟨t, p⟩ := tp
    cases t with
    | none => cases bad
    | some ticket =>
      dsimp only at bad
      split at bad
      · split at bad
        · cases bad; decide
        · cases bad
      · cases bad; decide

private theorem release_queued (h : Handle) (a b : Owned.Arena) (id : Nat)
    (ok : Owned.release h a id = some b) : b.port.queued = a.port.queued := by
  unfold Owned.release at ok
  cases hl : a.live.lookup id with
  | none => simp [hl] at ok
  | some blk =>
    cases blk with
    | sender _ => simp [hl] at ok
    | middleware _ => simp [hl] at ok
    | receiver m t =>
      cases hd : drop h a.port t with
      | none => simp [hl, hd, guard] at ok
      | some pend =>
        cases hc : cleanup pend t with
        | none => simp [hl, hd, hc, guard] at ok
        | some dn =>
          simp [hl, hd, hc, guard] at ok
          split at ok
          · cases ok
            show dn.queued = a.port.queued
            simp only [drop] at hd
            split at hd; · cases hd
            cases hd
            simp only [cleanup] at hc
            split at hc
            · cases hc; rfl
            · cases hc
          · cases ok

/-- A scan with a budget of at least one more than the queued frames never stops early:
every round either ends the attempt or dequeues one frame, and release never refills the queue. -/
theorem pullScan_sufficient (h : Handle) (i : Nat) (accepts : Message → Bool) (ev : Signal)
    (n : Nat) (a : Owned.Arena) (enough : a.port.queued.length < n) :
    Owned.pullScan h a i accepts ev n ≠ .error .resourceExhausted := by
  induction n generalizing a with
  | zero => omega
  | succ k ih =>
    simp only [Owned.pullScan, bind, Except.bind, pure, Except.pure]
    cases hr : Owned.receive h a i false ev with
    | error c => exact fun e => receive_code h a i ev c hr (by cases e; rfl)
    | ok r =>
      obtain ⟨res, a1⟩ := r
      try dsimp only
      cases res with
      | none => intro e; cases e
      | some id =>
        try dsimp only
        have shrink := receive_shrinks h a a1 i id ev hr
        cases hRead : Owned.read a1 id with
        | none => intro e; cases e
        | some m =>
          try dsimp only
          cases hAcc : accepts m with
          | true => intro e; cases e
          | false =>
            try dsimp only
            apply ih
            cases hRel : Owned.release h a1 id with
            | none => simp only [Option.getD_none]; omega
            | some a2 => simp only [Option.getD_some, release_queued h a1 a2 id hRel]; omega

/-- The public pull attempt never stops early: its internal budget is always sufficient, so a
`UCode.ResourceExhausted` early stop can never be observed from `pullFirstAdmitted`. -/
theorem pullFirstAdmitted_never_exhausted (h : Handle) (a : Owned.Arena) (i : Nat)
    (accepts : Message → Bool) (ev : Signal) :
    Owned.pullFirstAdmitted h a i accepts ev ≠ .error .resourceExhausted :=
  pullScan_sufficient h i accepts ev _ a (Nat.lt_succ_self _)

/-- Outside callback barrier (`req~utransport-owned-teardown-waits-running~2`,
`req~utransport-zerocopy-teardown-waits-running~3`): an outside close while a callback other than
the caller runs waits (`none`), whether or not the route is already closed. -/
theorem outside_close_waits (h : Handle) (s : Port) (b : Boundary) (c : Callback)
    (caller : Option Callback) (running : s.running = some c) (other : caller ≠ some c) :
    control h s b .close caller = (none, s) := by
  have hb : s.barrier caller = true := by
    simp [Port.barrier, running]
    exact fun e => other e.symm
  simp [control, hb]

/-- Repeat-close barrier (`req~utransport-owned-teardown-repeat-noop~2`,
`req~utransport-zerocopy-teardown-repeat-noop~3`): after an in-callback self-close, a second,
outside close of the closed route still waits while that callback runs, instead of returning Ok. -/
theorem closed_outside_close_waits (h : Handle) (s : Port) (b : Boundary) (c : Callback)
    (running : s.running = some c) :
    control h s.close b .close none = (none, s.close) := by
  apply outside_close_waits h s.close b c none (by simp [Port.close, running])
  simp

/-- Self-close never waits (`req~utransport-owned-teardown-from-sink~2`): a close from within
the running callback completes with Ok and ends admission. -/
theorem self_close_never_waits (h : Handle) (s : Port) (b : Boundary) (c : Callback)
    (running : s.running = some c) (open_ : s.closed = false) :
    control h s b .close (some c) = (some .ok, s.close) := by
  simp [control, Port.barrier, running, open_]

/-- A successful outside close (`some .ok` with no caller) implies that no callback is running
on the route: the barrier is never bypassed through the closed-route no-op. -/
theorem outside_close_ok_quiescent (h : Handle) (s : Port) (b : Boundary)
    (ok : (control h s b .close none).1 = some .ok) : s.running = none := by
  cases hr : s.running with
  | none => rfl
  | some c =>
    have := outside_close_waits h s b c none hr (by simp)
    rw [this] at ok
    cases ok

/-- Shared rule across entry points: `Owned.manage` and `ZeroCopy.step` both delegate to
`control`, so an outside repeat close on an already closed route with a running callback
waits and changes nothing in either storage model. -/
theorem entry_points_share_barrier (h : Handle) (a : Owned.Arena) (p : ZeroCopy.Pool)
    (c : Callback) (boundA : a.bound.all (· == h.route) = true)
    (runA : a.port.running = some c) (runP : p.port.running = some c) :
    Owned.manage h a .close none = (none, a) ∧
      ZeroCopy.step h p (.control .close none) = ZeroCopy.reconcile p p.port := by
  have hA := outside_close_waits h a.port .library c none runA (by simp)
  have hP := outside_close_waits h p.port .library c none runP (by simp)
  constructor
  · simp [Owned.manage, boundA, hA]
  · simp [ZeroCopy.step, hP]

/-- Setup does not imply realizability (eval-02 T19, C03/C04): a route whose source is a concrete
method address (resource 1) with no sink accepts no valid message at all, since no message type's
shape admits that source/sink pair. No setup refusal is mandated for such a route. -/
theorem method_source_sinkless_unrealizable (r : Route) (m : Message)
    (src : r.source.resource = 1) (noSink : r.sink = none) : r.accepts m = false := by
  cases hv : m.valid
  · simp [Route.accepts, hv]
  · cases hs : (r.source == m.source) with
    | false => simp [Route.accepts, hv, hs]
    | true =>
      have hsrc : m.source.resource = 1 := by rw [← beq_iff_eq.mp hs, src]
      cases hk : (r.sink == m.sink) with
      | false => simp [Route.accepts, hv, hs, hk]
      | true =>
        have hsink : m.sink = none := by rw [← beq_iff_eq.mp hk, noSink]
        exfalso
        simp only [Message.valid, Bool.and_eq_true] at hv
        have hShape := hv.1.1.1.1.2
        cases hkind : m.kind <;> simp [Message.shape, hkind, hsrc, hsink] at hShape

/-- Fixture: an admitted Owned topic route (source resource `0x9876`, no sink). -/
private def topicRoute : Route :=
  { number := 23, source := ⟨"device1", 0x3BA, 1, 3, 0x9876⟩, storage := .owned, encoding := 9 }

/-- Realizable class witness: a topic route with no sink accepts a valid Publish, and allocation
plus a successful send transition exist for it (eval-02 T19). -/
theorem topic_route_realizable :
    let h : Handle := ⟨topicRoute, { storage := .owned }, by decide⟩
    let m : Message :=
      { id := ⟨0x03E87000, 0x8000000000000001⟩, source := ⟨"device1", 0x3BA, 1, 3, 0x9876⟩,
        kind := .publish, encoding := some 9, payload := some [2, 4, 6] }
    topicRoute.accepts m = true ∧ (Owned.allocate h {} m).isSome = true := by
  decide

end UPProtocol.Transport
