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
    (xs : List Adapter.Offer) (d : Adapter.Direction) (r : Option Route) (m : Message)
    (why : String) (owner : a.live.lookup id = some ⟨d, r, m⟩)
    (bound : d = .toClassic → r = some h.route) (ok : Adapter.reasons h d m xs = []) :
    (Adapter.cross h a id (some xs) (.lost why)).1 = .downstream (.lost why) none ∧
      (Adapter.cross h a id (some xs) (.lost why)).2.live.lookup id = none := by
  have hCheck : (d == .toClassic && r != some h.route) = false := by
    cases d with
    | toFrame => simp
    | toClassic => simp [bound rfl]
  simp [Adapter.cross, owner, hCheck, ok, List.lookup_eq_none_iff]
  grind

/-- A frame-origin owner bound to route `r0` cannot be crossed with a different route handle
`h`: `Adapter.cross` refuses by name with `.routeMismatch` before matching offers or charging
copies, leaving the ledger verbatim unchanged
(`req~sdk-owned-frame-adapter-crossing-routes-stated~1`,
`req~sdk-owned-frame-adapter-refused-stays~1`). -/
theorem adapter_route_mismatch_refused (h : Handle) (a : Adapter.Ledger) (id : Nat)
    (offers : List Adapter.Offer) (r0 : Route) (m : Message) (outcome : Adapter.Outcome)
    (owner : a.live.lookup id = some ⟨.toClassic, some r0, m⟩) (ne : r0 ≠ h.route) :
    Adapter.cross h a id (some offers) outcome =
      (.refused [.routeMismatch (some r0.number) h.route.number], a) := by
  have hNe : (some r0 != some h.route) = true := by simpa using ne
  simp [Adapter.cross, owner, hNe]

/-- Regression: crossing from Classic to Owned route 23 binds route 23 to live
frame id 1; supplying a handle for route 24 (even when route 24 is offered) refuses by name
with `.routeMismatch (some 23) 24` and leaves the ledger unchanged, while a valid route 23
return crossing succeeds. -/
theorem adapter_route_relabel_regression :
    let src : Uri := ⟨"ecu1", 0x100, 1, 1, 0x9000⟩
    let id : Id := ⟨0x03E87000, 0x8000000000000001⟩
    let m : Message :=
      { id := id, kind := .publish, source := src, encoding := some 9, payload := some [] }
    let r23 : Route := { number := 23, source := src, storage := .owned, encoding := 9 }
    let r24 : Route := { number := 24, source := src, storage := .owned, encoding := 9 }
    let cap : Capability := { storage := .owned }
    let h23 : Handle := ⟨r23, cap, by decide⟩
    let h24 : Handle := ⟨r24, cap, by decide⟩
    let toFrame23 : Adapter.Offer :=
      { route := r23, direction := .toFrame, kind := .publish, encoding := some 9,
        maxBytes := 8, copies := 1, allocations := 1 }
    let toClassic24 : Adapter.Offer :=
      { route := r24, direction := .toClassic, kind := .publish, encoding := some 9,
        maxBytes := 8, copies := 1, allocations := 1 }
    let toClassic23 : Adapter.Offer := { toClassic24 with route := r23 }
    let a0 := Adapter.deposit {} .classic m
    let (res1, a1) := Adapter.cross h23 a0 0 (some [toFrame23]) .delivered
    let r23Refused := Adapter.cross h23 a1 1 (some [toClassic24]) .delivered
    let r24Mismatch := Adapter.cross h24 a1 1 (some [toClassic24]) .delivered
    let r23Valid := Adapter.cross h23 a1 1 (some [toClassic23]) .delivered
    res1 = .downstream .delivered (some 1) ∧
    r23Refused = (.refused [.unsupported 23 .publish (some 9)], a1) ∧
    r24Mismatch = (.refused [.routeMismatch (some 23) 24], a1) ∧
    r23Valid.1 = .downstream .delivered (some 2) ∧
    r23Valid.2.live.lookup 1 = none ∧
    r23Valid.2.live.lookup 2 = some ⟨.toFrame, none, m⟩ := by
  decide +kernel

/-- Regression (`def~sdk-owned-frame-adapter-refusal-reason-rule~1`): under
simultaneous copy=0 and allocation=0 budget failures, `Adapter.reasons` names `.undeclaredCopy`
(at least one actual trigger without imposing exhaustive enumeration); when a copy-capable offer
still has zero allocations it names `.undeclaredAllocation`. -/
theorem adapter_reasons_simultaneous_triggers :
    let src : Uri := ⟨"ecu1", 0x100, 1, 1, 0x9000⟩
    let id : Id := ⟨0x03E87000, 0x8000000000000001⟩
    let m : Message :=
      { id := id, kind := .publish, source := src, encoding := some 9, payload := some [1] }
    let r23 : Route := { number := 23, source := src, storage := .owned, encoding := 9 }
    let cap : Capability := { storage := .owned }
    let h23 : Handle := ⟨r23, cap, by decide⟩
    let zeroBoth : Adapter.Offer :=
      { route := r23, direction := .toClassic, kind := .publish, encoding := some 9,
        maxBytes := 8, copies := 0, allocations := 0 }
    let zeroAlloc : Adapter.Offer := { zeroBoth with copies := 1, allocations := 0 }
    Adapter.reasons h23 .toClassic m [zeroBoth] = [.undeclaredCopy] ∧
    Adapter.reasons h23 .toClassic m [zeroAlloc] = [.undeclaredAllocation] ∧
    !(Adapter.reasons h23 .toClassic m [zeroBoth]).isEmpty := by
  decide +kernel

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
    typedSend h a attrs n codec e = ⟨.notFound, a, none⟩ := by
  simp [typedSend, unknown]

/-- On a known route within bound, a codec failure reports its exact status and
leaves the arena unchanged, with no live allocation or copy. -/
theorem typed_codec_status (h : Handle) (a : Arena) (attrs : Message) (n : Nat) (codec : Encoder)
    (e : Signal) (f : CodecFailure) (known : routeKnown h a) (small : n ≤ h.route.maxBytes)
    (bad : codec n = .error f) : typedSend h a attrs n codec e = ⟨f.status, a, none⟩ := by
  simp [typedSend, known, Nat.not_lt.mpr small, bad]

/-- Once `typedSend` enters `send` and `send` ends with an error (`code ≠ .ok`), `typedSend`
preserves the post-send arena and returns the original sender ID so the caller can retry or
release it (`req~sdk-handoff-send-failure-frame-kept~1`,
`req~sdk-handoff-send-failure-frame-unchanged~1`). -/
theorem typed_send_failure_keeps_sender (h : Handle) (a b : Arena) (attrs : Message) (n id : Nat)
    (codec : Encoder) (bs : Bytes) (ev : Signal)
    (known : routeKnown h a = true) (small : n ≤ h.route.maxBytes)
    (hEnc : codec n = .ok bs) (hLen : bs.length = n)
    (hAlloc : allocate h a { attrs with encoding := some h.route.encoding, payload := some bs } =
      some (id, b))
    (hFail : (send h b id ev).1 ≠ .ok) :
    let res := typedSend h a attrs n codec ev
    res.code = (send h b id ev).1 ∧ res.arena = (send h b id ev).2 ∧
      res.retained = some id := by
  simp [typedSend, known, Nat.not_lt.mpr small, hEnc, hLen, hAlloc, guard, hFail]

/-- When `typedSend`'s `send` succeeds, the sender block is consumed and `retained = none`. -/
theorem typed_send_success_consumes (h : Handle) (a b : Arena) (attrs : Message) (n id : Nat)
    (codec : Encoder) (bs : Bytes) (ev : Signal)
    (known : routeKnown h a = true) (small : n ≤ h.route.maxBytes)
    (hEnc : codec n = .ok bs) (hLen : bs.length = n)
    (hAlloc : allocate h a { attrs with encoding := some h.route.encoding, payload := some bs } =
      some (id, b))
    (hOk : (send h b id ev).1 = .ok) :
    let res := typedSend h a attrs n codec ev
    res.code = .ok ∧ res.retained = none ∧ res.arena.live.lookup id = none := by
  have hDead := success_erases h b id ev hOk
  simp [typedSend, known, Nat.not_lt.mpr small, hEnc, hLen, hAlloc, guard, hOk, hDead]

/-- Regression: on `.linkDown` and `.ackLost`, `typedSend` retains sender id 0
with unchanged attributes and payload `[77]` for retry or `releaseSender`, while `.normal`
consumes id 0 and a pre-send codec failure allocates nothing. -/
theorem typed_send_error_retention_regression :
    let src : Uri := ⟨"ecu1", 0x100, 1, 1, 0x9000⟩
    let mid : Id := ⟨0x03E87000, 0x8000000000000001⟩
    let attrs : Message := { id := mid, kind := .publish, source := src }
    let rt : Route := { number := 23, source := src, storage := .owned, encoding := 9 }
    let cap : Capability := { storage := .owned }
    let h : Handle := ⟨rt, cap, by decide⟩
    let expectedMsg : Message := { attrs with encoding := some 9, payload := some [77] }
    let rDown := typedSend h {} attrs 1 (fun _ => .ok [77]) .linkDown
    let rAck := typedSend h {} attrs 1 (fun _ => .ok [77]) .ackLost
    let rOk := typedSend h {} attrs 1 (fun _ => .ok [77]) .normal
    let rPre := typedSend h {} attrs 1 (fun _ => .error .invalidInput) .normal
    let retryDown := send h rDown.arena 0 .normal
    rDown.code = .unavailable ∧ rDown.retained = some 0 ∧
    (match rDown.arena.live.lookup 0 with
      | some (.sender s) => s.message == expectedMsg
      | _ => false) = true ∧
    retryDown.1 = .ok ∧ retryDown.2.live.lookup 0 = none ∧
    (releaseSender h rDown.arena 0).any (fun a => a.live.lookup 0 == none) = true ∧
    rAck.code = .unknown ∧ rAck.retained = some 0 ∧ rAck.arena.port.queued.length = 1 ∧
    (match rAck.arena.live.lookup 0 with
      | some (.sender s) => s.message == expectedMsg
      | _ => false) = true ∧
    (releaseSender h rAck.arena 0).any (fun a => a.live.lookup 0 == none) = true ∧
    rOk.code = .ok ∧ rOk.retained = none ∧ rOk.arena.live.lookup 0 = none ∧
    rPre = ⟨.invalidArgument, {}, none⟩ := by
  decide +kernel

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

/-- A handle with non-Owned storage is rejected with `NotFound` by `Owned.receive`, even on an
empty arena (`req~sdk-owned-frame-unknown-route-pull~1`). -/
theorem foreign_storage_receive_not_found (h : Handle) (a : Arena) (i : Nat) (push : Bool)
    (ev : Signal) (hForeign : h.route.storage ≠ .owned) :
    receive h a i push ev = .error .notFound := by
  have hm : routeMatches h a = false := by
    simp [routeMatches, beq_eq_false_iff_ne.mpr hForeign]
  simp [receive, hm, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- A handle with non-Owned storage cannot attach, activate, detach, or close an Owned arena:
sink controls return `NotFound` and `close` is a safe no-op (`Ok`) leaving the arena unchanged
(`req~sdk-owned-frame-unknown-route-attach~1`, `req~sdk-owned-frame-unknown-route-activate~1`,
`req~utransport-owned-teardown-repeat-noop~2`). -/
theorem foreign_storage_manage (h : Handle) (a : Arena) (cmd : Control) (caller : Option Callback)
    (hForeign : h.route.storage ≠ .owned) :
    manage h a cmd caller = (some (if cmd == .close then .ok else .notFound), a) := by
  have hm : routeMatches h a = false := by
    simp [routeMatches, beq_eq_false_iff_ne.mpr hForeign]
  simp [manage, hm, unknown]

/-- On an arena bound to route `r`, any different route handle fails sink controls with
`NotFound` and treats `close` as an unchanged `Ok` no-op. -/
theorem foreign_route_manage (h : Handle) (a : Arena) (r : Route) (cmd : Control)
    (caller : Option Callback) (hBound : a.bound = some r) (hNe : r ≠ h.route) :
    manage h a cmd caller = (some (if cmd == .close then .ok else .notFound), a) := by
  have hm : routeMatches h a = false := by
    simp [routeMatches, hBound, beq_eq_false_iff_ne.mpr hNe]
  simp [manage, hm, unknown]

/-- Regression: a foreign Zero-Copy handle fails `receive` and push sink controls
with `NotFound`, its `close` is a no-op leaving the empty arena open for a valid Owned
allocation, while the real Owned push route keeps its repeat-close callback barrier. -/
theorem foreign_handle_isolation_regression :
    let src : Uri := ⟨"ecu1", 0x100, 1, 1, 0x9000⟩
    let mid : Id := ⟨0x03E87000, 0x8000000000000001⟩
    let m : Message :=
      { id := mid, kind := .publish, source := src, encoding := some 9, payload := some [1] }
    let ownRt : Route :=
      { number := 23, source := src, storage := .owned, delivery := .borrowed, encoding := 9 }
    let zcRt : Route :=
      { number := 24, source := src, storage := .zeroCopy, delivery := .borrowed, encoding := 9 }
    let hOwn : Handle := ⟨ownRt, { storage := .owned }, by decide⟩
    let hZc : Handle := ⟨zcRt, { storage := .zeroCopy }, by decide⟩
    let zcClose := manage hZc {} .close
    let aAlloc := (allocate hOwn zcClose.2 m).map Prod.snd |>.getD {}
    let aAtt := (manage hOwn aAlloc (.attach 5)).2
    let aAct := (manage hOwn aAtt .activate).2
    let aSent := (send hOwn aAct 0 .normal).2
    let aRun := ((receive hOwn aSent 0 true).toOption.map Prod.snd).getD {}
    let aSelfClosed := (manage hOwn aRun .close aRun.port.running).2
    (match receive hZc {} 0 false with | .error .notFound => true | _ => false) = true ∧
    manage hZc {} (.attach 5) = (some .notFound, {}) ∧
    manage hZc {} .activate = (some .notFound, {}) ∧
    zcClose = (some .ok, {}) ∧
    (allocate hOwn zcClose.2 m).isSome = true ∧
    aSelfClosed.port.closed = true ∧
    manage hOwn aSelfClosed .close none = (none, aSelfClosed) := by
  decide +kernel

/-- When no callback is running, `Owned.returned` is completely inert and preserves pending
returns verbatim. -/
theorem returned_idle_inert (h : Handle) (a : Arena) (hIdle : a.port.running = none) :
    returned h a = a := by
  unfold returned
  split
  · rfl
  · simp [hIdle]

/-- `Owned.returned` never discards preexisting pending deferred returns
(`req~utransport-owned-push-retained-valid~1`, `req~utransport-owned-release-nothing-else~1`). -/
theorem returned_preserves_pending (h : Handle) (a : Arena) :
    (returned h a).port.pending = a.port.pending := by
  unfold returned
  split
  · rfl
  · cases hr : a.port.running with
    | none => rfl
    | some c =>
      cases hd : h.route.delivery with
      | pull => simp [finishCall, hr, hd]
      | retained => simp [finishCall, hr, hd]
      | borrowed =>
        simp [finishCall, hr, hd, cleanup]

/-- Regression: a revoked retained frame's pending ticket survives an unrelated
second retained callback return and remains completable exactly once; idle `returned` leaves
pending untouched; and a borrowed callback cleans up only its own ticket. -/
theorem returned_preserves_deferred_regression :
    let src : Uri := ⟨"ecu1", 0x100, 1, 1, 0x9000⟩
    let mid : Id := ⟨0x03E87000, 0x8000000000000001⟩
    let m1 : Message :=
      { id := mid, kind := .publish, source := src, encoding := some 9, payload := some [1] }
    let m2 : Message :=
      { id := mid, kind := .publish, source := src, encoding := some 9, payload := some [2] }
    let rRet : Route :=
      { number := 25, source := src, storage := .owned, delivery := .retained, depth := 2,
        encoding := 9 }
    let hRet : Handle := ⟨rRet, { storage := .owned, depth := 2 }, by decide⟩
    let a0 := (manage hRet ((manage hRet {} (.attach 7)).2) .activate).2
    let a1 := (allocate hRet a0 m1).map (fun (id, a) => (send hRet a id .normal).2) |>.getD {}
    let a2 := (allocate hRet a1 m2).map (fun (id, a) => (send hRet a id .normal).2) |>.getD {}
    let (id1, a3) := match receive hRet a2 0 true with
      | .ok (some id, a) => (id, a)
      | _ => (99, {})
    let a4 := returned hRet a3
    let (t1, a5) := (revoke hRet a4 id1).getD (⟨⟨0, 0, 0⟩, 0⟩, {})
    let aIdle := returned hRet a5
    let (id2, a6) := match receive hRet a5 0 true with
      | .ok (some id, a) => (id, a)
      | _ => (99, {})
    let a7 := returned hRet a6
    let aDone := (completeDeferred hRet a7 t1).getD {}
    -- Borrowed control with preexisting unrelated pending ticket
    let rBor : Route := { rRet with number := 26, delivery := .borrowed }
    let hBor : Handle := ⟨rBor, { storage := .owned, depth := 2 }, by decide⟩
    let tOther : Ticket := ⟨⟨26, 99, 1⟩, 0⟩
    let b0 := (manage hBor ((manage hBor {} (.attach 8)).2) .activate).2
    let b1 := (allocate hBor b0 m1).map (fun (id, a) => (send hBor a id .normal).2) |>.getD {}
    let b2 := match receive hBor b1 0 true with | .ok (_, a) => a | _ => {}
    let bWithPend := { b2 with port := { b2.port with pending := [tOther] } }
    let bAfter := returned hBor bWithPend
    aIdle = a5 ∧
    a7.port.pending = [t1] ∧
    (completeDeferred hRet a7 t1).isSome = true ∧
    (completeDeferred hRet aDone t1).isNone = true ∧
    read a7 id2 = some m2 ∧
    bAfter.port.pending = [tOther] ∧
    bAfter.port.running = none := by
  decide +kernel


theorem receive_foreign (h : Handle) (a : Arena) (i : Nat) (push : Bool) (ev : Signal)
    (foreign : a.bound ≠ some h.route) : receiveChecked h a i push ev = .error .notFound := by
  simp [receiveChecked, foreign]
  rfl

theorem receive_missing (h : Handle) (a : Arena) (i : Nat) (push : Bool) (ev : Signal)
    (t : Ticket) (p : Port) (bound : a.bound = some h.route) (own : routeMatches h a)
    (hit : takeNextChecked h a.port i push ev = .ok (some t,p))
    (lost : a.live.lookup t.key.index = none) :
    receiveChecked h a i push ev = .error .dataLoss := by
  simp [receiveChecked, own, bound, hit, lost, Bind.bind, Except.bind]
  rfl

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
    simp only [Route.producibleExtent, hOwn]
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

/-- Operational reachability for ALL admitted Owned routes (both serialized and native,
single-extent and dual-extent): every route-accepted message (absent, empty, short, or full)
allocates a live sender sample that satisfies `ready` for every selected path and succeeds in
`consume h s .send` (`req~binding-lending-producer-extent-route-refused~1`,
`req~binding-lending-initialized-extent~2`). -/
theorem owned_allocate_send_ready (h : Handle) (m : Message)
    (hOwn : h.route.storage = .owned) (hAcc : h.route.accepts m = true) :
    ∃ (n : Nat) (a : Owned.Arena) (s : Sample),
      Owned.allocate h {} m = some (n, a) ∧
      a.live.lookup n = some (.sender s) ∧
      (∀ p ∈ h.route.paths, ready h.route s p.path = true) ∧
      (consume h s .send).isSome = true := by
  cases hw : h.route.wire with
  | native id size align =>
    exact owned_native_allocate_send_ready h m id size align hOwn hw hAcc
  | serialized =>
    have hExt : h.route.effectiveExtents = .bounded := by
      have adm := h.admitted
      unfold setup at adm
      cases hp : prepare h.route h.capability with
      | some _ => simp [hp] at adm
      | none =>
        simp only [hp, Option.orElse_none] at adm
        split at adm; · simp at adm
        split at adm; · simp at adm
        split at adm; · simp at adm
        simp only [hw] at adm
        cases he : h.route.extents with
        | none => simp [Route.effectiveExtents, he, hw]
        | some ext =>
          cases ext with
          | bounded => simp [Route.effectiveExtents, he]
          | single _ => simp [he] at adm
          | dual _ _ => simp [he] at adm
    have hLen : h.route.producibleExtent ≤ m.bytes.length := by
      simp [Route.producibleExtent, hOwn, hExt, Extents.shortest]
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
    let s : Sample := ⟨m, none, (List.range m.bytes.length).map (·, Origin.wire),
      h.capability.complement, []⟩
    have hReady : ∀ p ∈ h.route.paths, ready h.route s p.path = true :=
      fun p hp => admitted_realizable_ge h m Origin.wire (by decide) hLen p hp
    have hSendReady : ready h.route s .send = true := by
      obtain ⟨p, hpMem, hpEq⟩ := hHasSend
      simpa [hpEq] using hReady p hpMem
    refine ⟨0, { bound := some h.route, next := 1, live := [(0, .sender s)] }, s, ?_, rfl,
      hReady, ?_⟩
    · simp [Owned.allocate, guard, hOwn, hAcc, hw, Sample.write, Sample.fill, hFillAll, s]
    · simp [consume, hSendReady]

/-- Regression: an Owned serialized route (`maxBytes = 4`) refuses a fixed send
requirement on Library index 3 at `prepare`/`setup`, while admitting sample-relative `none`
where absent, empty, short (`[11]`), and full (`[1,2,3,4]`) samples all allocate and send
with `.ok`; a Zero-Copy 4-byte route admits fixed index 3 (`producibleExtent = 4`) and refuses
index 4. -/
theorem owned_serialized_extent_regression :
    let src : Uri := ⟨"ecu1", 0x100, 1, 1, 0x9000⟩
    let mid : Id := ⟨0x03E87000, 0x8000000000000001⟩
    let rtBad : Route :=
      { number := 40, source := src, storage := .owned, maxBytes := 4, encoding := 9,
        paths := [⟨.send, [], some [3]⟩] }
    let rtOk : Route := { rtBad with paths := [⟨.send, [], none⟩] }
    let cap : Capability := { storage := .owned, maxBytes := 4 }
    let h : Handle := ⟨rtOk, cap, by decide⟩
    let mAbs : Message := { id := mid, kind := .publish, source := src }
    let mEmp : Message :=
      { id := mid, kind := .publish, source := src, encoding := some 9, payload := some [] }
    let mShort : Message :=
      { id := mid, kind := .publish, source := src, encoding := some 9, payload := some [11] }
    let mFull : Message :=
      { id := mid, kind := .publish, source := src, encoding := some 9,
        payload := some [1, 2, 3, 4] }
    let zcOk : Route := { rtBad with storage := .zeroCopy }
    let zcBad : Route := { zcOk with paths := [⟨.send, [], some [4]⟩] }
    let zcCap : Capability := { storage := .zeroCopy, maxBytes := 4 }
    let sendsOk := fun m => (Owned.allocate h {} m).any fun (id, a) =>
      (Owned.send h a id .normal).1 == .ok
    Extents.bounded.shortest = 0 ∧
    rtBad.producibleExtent = 0 ∧
    setup rtBad cap = some ⟨40, .failedPrecondition, .requiredExtent .send⟩ ∧
    sendsOk mAbs = true ∧ sendsOk mEmp = true ∧
    sendsOk mShort = true ∧ sendsOk mFull = true ∧
    zcOk.producibleExtent = 4 ∧
    setup zcOk zcCap = none ∧
    setup zcBad zcCap = some ⟨40, .failedPrecondition, .requiredExtent .send⟩ := by
  decide +kernel

/-- Native route alignment must equal the native type's alignment
(`req~wire-native-alignment-declared~1`), even when the provider backing is over-aligned and
divisible by both alignments. -/
theorem native_alignment_must_match_type (r : Route) (c : Capability) (id size align : Nat)
    (hNat : r.wire = .native id size align) (hMis : r.alignment ≠ align)
    (hPrep : prepare r c = none)
    (hW : ¬ (c.writable < r.maxBytes || !r.paths.any (·.path == .send)))
    (hRel : ¬ (r.nonblockingRelease && !c.deferredReturn))
    (hHeap : r.heap = derivedHeap c) :
    setup r c = some ⟨r.number, .failedPrecondition, .layout id⟩ ∧ admitRoute r c = none := by
  have hNe : (r.alignment != align) = true := by simpa using hMis
  have hW' : (c.writable < r.maxBytes || !r.paths.any (·.path == .send)) = false := by
    cases hb : (c.writable < r.maxBytes || !r.paths.any (·.path == .send)) <;> simp_all
  have hRel' : (r.nonblockingRelease && !c.deferredReturn) = false := by
    cases hb : (r.nonblockingRelease && !c.deferredReturn) <;> simp_all
  have hHeapNe : (r.heap != derivedHeap c) = false := by
    rw [hHeap]; cases derivedHeap c <;> decide
  have hS : setup r c = some ⟨r.number, .failedPrecondition, .layout id⟩ := by
    unfold setup
    simp [hPrep, hW', hRel', hHeapNe, hNat, hNe]
  exact ⟨hS, refused_setup r c _ hS⟩

/-- Regression (`req~wire-native-alignment-declared~1`): for native layout 3
(size 4, type alignment 4) on over-aligned 8-byte backing, declaring alignment 4 passes setup,
while falsely declaring alignment 8 is refused with `.layout 3`. -/
theorem native_alignment_regression :
    let src : Uri := ⟨"ecu1", 0x100, 1, 1, 0x9000⟩
    let base : Route :=
      { number := 41, source := src, storage := .owned, wire := .native 3 4 4,
        maxBytes := 4, alignment := 4 }
    let badDecl : Route := { base with alignment := 8 }
    let overCap : Capability := { storage := .owned, maxBytes := 4, alignment := 8, layouts := [3] }
    setup base overCap = none ∧
    (admitRoute base overCap).isSome = true ∧
    setup badDecl overCap = some ⟨41, .failedPrecondition, .layout 3⟩ ∧
    admitRoute badDecl overCap = none := by
  decide +kernel

/-- Dual-extent Owned native allocation witness: on an admitted dual-extent `(48, 64)` Owned
native route inspecting exact Library indices `[0, 47]`, BOTH length-48 and length-64 accepted
messages allocate and satisfy `ready` and `consume` for `.send` and `.inspect`, while a path
requirement at index `48` (outside the shortest extent `48`) is refused at `prepare` with
`.requiredExtent`. -/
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
    let allocReady := fun m => (Owned.allocate h {} m).any fun (bid, a) =>
      match a.live.lookup bid with
      | some (.sender s) =>
        ready rt s .send && ready rt s .inspect &&
          (consume h s .send).isSome && (consume h s .inspect).isSome
      | _ => false
    prepare badRt cap = some ⟨42, .failedPrecondition, .requiredExtent .inspect⟩ ∧
    rt.producibleExtent = 48 ∧
    (Owned.allocate h {} mShort).isSome = true ∧
    (Owned.allocate h {} mLong).isSome = true ∧
    allocReady mShort = true ∧
    allocReady mLong = true := by
  decide +kernel

/-- (`req~sdk-owned-frame-pull-admitted-frame-delivered~2`): when a nonblocking pull
attempt dequeues a frame that passes Library receive checks (`accepts m = true`), the attempt
ends with that frame as its frame outcome (`some id`), delivering `m` and never returning empty. -/
theorem pull_admitted_delivered (h : Handle) (a a1 : Owned.Arena) (i id : Nat)
    (accepts : Message → Bool) (m : Message) (fuel : Nat)
    (hRecv : Owned.receive h a i false .normal = .ok (some id, a1))
    (hRead : Owned.read a1 id = some m) (hAccepts : accepts m = true) :
    Owned.pullScan h a i accepts .normal (fuel + 1) = (.ok (some id), a1) := by
  simp [Owned.pullScan, hRecv, hRead, hAccepts]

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
    Owned.pullScan h a i accepts .normal (fuel + 2) = (.ok (some id2), a3) := by
  simp [Owned.pullScan, hRecv1, hRead1, hRej1, hRel1, hRecv2, hRead2, hAcc2]

/-- An explicit early stop is reported with a `UCode` alongside the current successor arena,
never as the empty outcome: a zero examination budget ends the scan with
`UCode.ResourceExhausted` and preserves `a`. -/
theorem pull_early_stop_reports_code (h : Handle) (a : Owned.Arena) (i : Nat)
    (accepts : Message → Bool) (event : Signal) :
    Owned.pullScan h a i accepts event 0 = (.error .resourceExhausted, a) := rfl

/-- When a fuel-1 scan rejects and releases the head frame (`a -> a1 -> a2`), it returns
`ResourceExhausted` paired with the updated successor arena `a2`, so retrying from `a2` starts
immediately at the next queued frame (`req~sdk-owned-frame-pull-rejected-outcome~2`). -/
theorem pullScan_early_stop_preserves_releases (h : Handle) (a a1 a2 a3 : Owned.Arena)
    (i id1 id2 : Nat) (accepts : Message → Bool) (m1 m2 : Message)
    (hRecv1 : Owned.receive h a i false .normal = .ok (some id1, a1))
    (hRead1 : Owned.read a1 id1 = some m1) (hRej1 : accepts m1 = false)
    (hRel1 : Owned.release h a1 id1 = some a2)
    (hRecv2 : Owned.receive h a2 i false .normal = .ok (some id2, a3))
    (hRead2 : Owned.read a3 id2 = some m2) (hAcc2 : accepts m2 = true) :
    Owned.pullScan h a i accepts .normal 1 = (.error .resourceExhausted, a2) ∧
    Owned.pullScan h a2 i accepts .normal 1 = (.ok (some id2), a3) := by
  simp [Owned.pullScan, hRecv1, hRead1, hRej1, hRel1, hRecv2, hRead2, hAcc2]

/-- Regression: queueing `[11]` then `[12]` and running `pullScan` with fuel 1
accepting only `[12]` releases `[11]` and returns `(.error .resourceExhausted, aAfter)` with
the first ticket completely gone; the second scan from `aAfter` starts at `[12]` and delivers
it; a binding fault after a rejection also returns the post-release arena. -/
theorem pullScan_retry_suffix_regression :
    let src : Uri := ⟨"ecu1", 0x100, 1, 1, 0x9000⟩
    let mid : Id := ⟨0x03E87000, 0x8000000000000001⟩
    let m11 : Message :=
      { id := mid, kind := .publish, source := src, encoding := some 9, payload := some [11] }
    let m12 : Message :=
      { id := mid, kind := .publish, source := src, encoding := some 9, payload := some [12] }
    let rt : Route :=
      { number := 23, source := src, storage := .owned, depth := 2, encoding := 9 }
    let h : Handle := ⟨rt, { storage := .owned, depth := 2 }, by decide⟩
    let a1 := (Owned.allocate h {} m11).map (fun (id, a) => (Owned.send h a id .normal).2)
      |>.getD {}
    let a2 := (Owned.allocate h a1 m12).map (fun (id, a) => (Owned.send h a id .normal).2)
      |>.getD {}
    let firstTicket : Ticket := ⟨⟨23, 1, 1⟩, 0⟩
    let accepts := fun (m : Message) => m.bytes == [12]
    let (res1, aAfter) := Owned.pullScan h a2 0 accepts .normal 1
    let (res2, aFinal) := Owned.pullScan h aAfter 0 accepts .normal 1
    let (resErr, aErr) := Owned.pullScan h aAfter 0 accepts .overrun 1
    (match res1 with | .error .resourceExhausted => true | _ => false) = true ∧
    !(aAfter.port.tickets.contains firstTicket) ∧
    aAfter.port.queued.length = 1 ∧
    (match res2 with
      | .ok (some id2) => Owned.read aFinal id2 == some m12
      | _ => false) = true ∧
    (match resErr with | .error .dataLoss => true | _ => false) = true ∧
    aErr = aAfter := by
  decide +kernel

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
    (Owned.pullScan h a i accepts ev n).1 ≠ .error .resourceExhausted := by
  induction n generalizing a with
  | zero => omega
  | succ k ih =>
    simp only [Owned.pullScan]
    cases hr : Owned.receive h a i false ev with
    | error c => exact fun e => receive_code h a i ev c hr (by cases e; rfl)
    | ok r =>
      obtain ⟨res, a1⟩ := r
      cases res with
      | none => intro e; cases e
      | some id =>
        have shrink := receive_shrinks h a a1 i id ev hr
        cases hRead : Owned.read a1 id with
        | none => intro e; simp [hRead] at e
        | some m =>
          cases hAcc : accepts m with
          | true => intro e; simp [hRead, hAcc] at e
          | false =>
            simp only [hRead, hAcc]
            apply ih
            cases hRel : Owned.release h a1 id with
            | none => simp only [Option.getD_none]; omega
            | some a2 => simp only [Option.getD_some, release_queued h a1 a2 id hRel]; omega

/-- The public pull attempt never stops early: its internal budget is always sufficient, so a
`UCode.ResourceExhausted` early stop can never be observed from `pullFirstAdmitted`. -/
theorem pullFirstAdmitted_never_exhausted (h : Handle) (a : Owned.Arena) (i : Nat)
    (accepts : Message → Bool) (ev : Signal) :
    (Owned.pullFirstAdmitted h a i accepts ev).1 ≠ .error .resourceExhausted :=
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

private theorem map_fst_zipIdx_custody {α : Type} (xs : List α) (k : Nat) :
    (xs.zipIdx k).map Prod.fst = xs := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih => simp [List.zipIdx_cons, ih]

/-- On any consistent Zero-Copy pool, every shared cell is pinned by a ticket, so
`ZeroCopy.reconcile p p.port = p`. -/
theorem zerocopy_reconcile_self (h : Handle) (p : ZeroCopy.Pool)
    (cons : ZeroCopy.consistent h p = true) : ZeroCopy.reconcile p p.port = p := by
  simp only [ZeroCopy.consistent, Bool.and_eq_true, List.all_eq_true] at cons
  have hPin := cons.2
  have hMap : p.cells.zipIdx.map (ZeroCopy.reclaim p.port) = p.cells := by
    have hEq : p.cells.zipIdx.map (ZeroCopy.reclaim p.port) = p.cells.zipIdx.map Prod.fst := by
      apply List.map_congr_left
      intro x hx
      obtain ⟨c, i⟩ := x
      have hci := (hPin (c, i) hx).2
      cases ho : c.owner with
      | free => simp [ZeroCopy.reclaim, ho]
      | writer w => simp [ZeroCopy.reclaim, ho]
      | shared m =>
        simp only [ho] at hci
        simp [ZeroCopy.reclaim, ho, hci]
    rw [hEq, map_fst_zipIdx_custody]
  cases p
  simp [ZeroCopy.reconcile, hMap]

/-- Shared repeat-close barrier across reachable Owned and Zero-Copy entry points
(`req~utransport-owned-teardown-repeat-noop~2`,
`req~utransport-zerocopy-teardown-repeat-noop~3`): given separate properly bound Owned and
Zero-Copy handles with running callbacks and a consistent Zero-Copy
pool, an outside close (including a repeat) waits (`none`) and changes nothing in either model. -/
theorem entry_points_share_barrier (hOwn hZc : Handle) (a : Owned.Arena) (p : ZeroCopy.Pool)
    (cOwn cZc : Callback) (ownStorage : hOwn.route.storage = .owned)
    (boundA : a.bound = some hOwn.route)
    (runA : a.port.running = some cOwn) (consP : ZeroCopy.consistent hZc p = true)
    (runP : p.port.running = some cZc) :
    Owned.manage hOwn a .close none = (none, a) ∧
      ZeroCopy.step hZc p (.control .close none) = p ∧
      ZeroCopy.close p none = none := by
  have hMatchA : Owned.routeMatches hOwn a = true := by
    simp [Owned.routeMatches, ownStorage, boundA]
  have hA := outside_close_waits hOwn a.port .library cOwn none runA (by simp)
  have hP := outside_close_waits hZc p.port .library cZc none runP (by simp)
  refine ⟨?_, ?_, ?_⟩
  · simp [Owned.manage, hMatchA, hA]
  · simp [ZeroCopy.step, hP, zerocopy_reconcile_self hZc p consP]
  · simp [ZeroCopy.close, runP]

/-- Reachable witness: constructs both an Owned closed-with-running-callback
arena and a consistent Zero-Copy closed-with-running-callback pool via real transitions and
verifies actual no-change on outside repeat close in both entry points. -/
theorem entry_points_share_barrier_reachable_witness :
    let src : Uri := ⟨"ecu1", 0x100, 1, 1, 0x9000⟩
    let mid : Id := ⟨0x03E87000, 0x8000000000000001⟩
    let m : Message :=
      { id := mid, kind := .publish, source := src, encoding := some 9, payload := some [1, 2] }
    let ownRt : Route :=
      { number := 50, source := src, storage := .owned, delivery := .borrowed, encoding := 9 }
    let zcRt : Route :=
      { number := 51, source := src, storage := .zeroCopy, delivery := .borrowed, encoding := 9,
        maxBytes := 4, slots := 1 }
    let hOwn : Handle := ⟨ownRt, { storage := .owned }, by decide⟩
    let hZc : Handle := ⟨zcRt, { storage := .zeroCopy, maxBytes := 4, slots := 1 }, by decide⟩
    let a0 := (Owned.manage hOwn ((Owned.manage hOwn {} (.attach 1)).2) .activate).2
    let a1 := (Owned.allocate hOwn a0 m).map (fun (id, a) => (Owned.send hOwn a id .normal).2)
      |>.getD {}
    let aRun := match Owned.receive hOwn a1 0 true with | .ok (_, a) => a | _ => {}
    let aClosed := (Owned.manage hOwn aRun .close aRun.port.running).2
    let p0 := (ZeroCopy.initial hZc).getD { bound := (zcRt, hZc.capability), cells := [] }
    let k : Key := ⟨51, 0, 1⟩
    let pRun := ([.control (.attach 2) none, .control .activate none,
      .grant 2 { m with payload := none }, .edit k (.write [1, 2]),
      .edit k .initializeTail, .edit k (.length (some 2)),
      .send k 51 .normal, .receive 0 true .normal] : List ZeroCopy.Event).foldl
      (ZeroCopy.advance hZc) p0
    let pClosed := ZeroCopy.advance hZc pRun (.control .close pRun.port.running)
    aClosed.port.closed = true ∧ aClosed.port.running.isSome = true ∧
    ZeroCopy.consistent hZc pClosed = true ∧ pClosed.port.closed = true ∧
    pClosed.port.running.isSome = true ∧
    Owned.manage hOwn aClosed .close none = (none, aClosed) ∧
    ZeroCopy.step hZc pClosed (.control .close none) = pClosed ∧
    ZeroCopy.close pClosed none = none := by
  decide +kernel

/-- Setup does not imply realizability: a route whose source is a concrete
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

/-- Realizable class witness: a topic route with no sink accepts a valid Publish, allocates a
sender block, and completes a successful `Owned.send` transition with one 3-byte copy event
and one queued ticket. -/
theorem topic_route_realizable :
    let h : Handle := ⟨topicRoute, { storage := .owned }, by decide⟩
    let m : Message :=
      { id := ⟨0x03E87000, 0x8000000000000001⟩, source := ⟨"device1", 0x3BA, 1, 3, 0x9876⟩,
        kind := .publish, encoding := some 9, payload := some [2, 4, 6] }
    topicRoute.accepts m = true ∧
    (Owned.allocate h {} m).isSome = true ∧
    (Owned.allocate h {} m).any (fun (id, a) =>
      let (code, b) := Owned.send h a id .normal
      code == .ok && b.live.lookup id == none &&
        b.copies == [⟨0, 1, 3⟩] && b.port.queued.length == 1) = true := by
  decide +kernel

/-- Incoming handoff: an inadmissible fanout/overflow combination (when earlier
setting checks pass) is refused in preparation with `InvalidArgument` naming `.overflow`, and
never yields an admitted handle. -/
theorem overflow_inadmissible_refused (r : Route) (c : Capability)
    (hAddr : r.source.concrete && r.sink.all Uri.valid)
    (hStor : r.storage = c.storage) (hMeth : c.methods.contains r.delivery)
    (hDepth : !(r.depth == 0 || r.depth > c.depth))
    (hSlots : !(r.slots == 0 || r.slots > c.slots || c.generationLimit == 0))
    (hBound : r.maxBytes ≤ c.maxBytes) (hEnc : r.encoding ≤ 65535)
    (hZero : !(r.zeroLength && !c.zeroLength))
    (hAlign : alignmentOk r.alignment && c.alignment ≠ 0 && c.alignment % r.alignment == 0)
    (hNodup : r.receivers.Nodup)
    (hBadOv : overflowAdmissible r c = false) :
    prepare r c = some ⟨r.number, .invalidArgument, .overflow⟩ ∧ admitRoute r c = none := by
  have hU : unsupported r c = some .overflow := by
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
      beq_eq_false_iff_ne, decide_eq_false_iff_not, beq_iff_eq, decide_eq_true_eq]
      at hAddr hDepth hSlots hZero hAlign
    unfold unsupported
    have hMethMem : r.delivery ∈ c.methods := List.contains_iff_mem.mp hMeth
    simp [hAddr.1, hAddr.2, hStor, hMethMem, hDepth.1, hDepth.2, hSlots.1, hSlots.2,
      Nat.not_lt.mpr hBound, Nat.not_lt.mpr hEnc, hZero, hAlign.1.1, hAlign.1.2, hAlign.2,
      hNodup, hBadOv]
  have hP := unsupported_first r c .overflow hU
  exact ⟨hP, refused_setup r c ⟨r.number, .invalidArgument, .overflow⟩ (by simp [setup, hP])⟩

/-- Incoming handoff: on an open `.atomic` route, whenever any receiver's queue
is full (`≥ r.depth`), `plan` returns `[]` and `publish` refuses with `.resourceExhausted`
without evicting any queued ticket. -/
theorem publish_atomic_full_refuses (r : Route) (s : Port) (k : Key) (i : Nat)
    (hOpen : s.closed = false) (hRoute : k.route = r.number)
    (hPol : r.policy = .atomic) (hMem : i ∈ r.receivers)
    (hFull : r.depth ≤ (s.queue i).length) :
    plan r s = [] ∧ publish r s k .normal = ⟨.resourceExhausted, s, []⟩ := by
  have hFiltLt : (r.receivers.filter fun j => decide ((s.queue j).length < r.depth)).length <
      r.receivers.length := by
    apply List.length_filter_lt_length_iff_exists.mpr
    exact ⟨i, hMem, by simp [Nat.not_lt.mpr hFull]⟩
  have hNe : (r.receivers.filter fun j => decide ((s.queue j).length < r.depth)).length ≠
      r.receivers.length := Nat.ne_of_lt hFiltLt
  have hPlan : plan r s = [] := by
    simp [plan, hPol, hNe]
  have hNonEmpty : r.receivers.isEmpty = false := by
    cases hr : r.receivers with
    | nil => simp [hr] at hMem
    | cons _ _ => rfl
  exact ⟨hPlan, by simp [publish, hPlan, hOpen, hRoute, hNonEmpty]⟩

/-- Incoming handoff: on an open single-receiver `.evict` route whose queue is
full with oldest entry `oldest`, `publish` commits `[i]` with `.ok`, `droppedOnEnqueue` names
`oldest`, and `enqueue` evicts `oldest` while appending `⟨k, i⟩`. -/
theorem publish_evict_full_evicts_oldest (r : Route) (s : Port) (k : Key) (i : Nat)
    (oldest : Ticket) (hOpen : s.closed = false) (hRoute : k.route = r.number)
    (hPol : r.policy = .evict) (hRec : r.receivers = [i])
    (hFull : r.depth ≤ (s.queue i).length) (hHead : (s.queue i).head? = some oldest) :
    droppedOnEnqueue r s [i] = [oldest] ∧
    publish r s k .normal = ⟨.ok, enqueue r s k [i], [i]⟩ ∧
    ⟨k, i⟩ ∈ (enqueue r s k [i]).queued := by
  have hDrop : droppedOnEnqueue r s [i] = [oldest] := by
    simp [droppedOnEnqueue, hPol, hFull, hHead]
  have hPlan : plan r s = [i] := by simp [plan, hPol, hRec]
  have hPub : publish r s k .normal = ⟨.ok, enqueue r s k [i], [i]⟩ := by
    simp [publish, hPlan, hOpen, hRoute, Signal.code]
  have hIn : ⟨k, i⟩ ∈ (enqueue r s k [i]).queued := by
    simp [enqueue]
  exact ⟨hDrop, hPub, hIn⟩

/-- Regression: filling a depth-1 queue shows `.evict` evicts the oldest ticket
and delivers the new one, `.atomic` refuses with `.resourceExhausted` keeping the original
ticket untouched, and multi-receiver `.atomic`/`.wait` without `atomicFanout` fails setup with
`.overflow`. -/
theorem overflow_fanout_enqueue_regression :
    let src : Uri := ⟨"ecu1", 0x100, 1, 1, 0x9000⟩
    let rEv : Route :=
      { number := 60, source := src, storage := .owned, depth := 1, receivers := [0],
        policy := .evict }
    let rAt : Route := { rEv with number := 61, policy := .atomic }
    let rMultiAt : Route := { rAt with receivers := [0, 1] }
    let capNoAtomic : Capability :=
      { storage := .owned, policies := [.refuse, .evict, .wait, .atomic], atomicFanout := false }
    let k1 : Key := ⟨60, 1, 1⟩
    let k2 : Key := ⟨60, 2, 1⟩
    let pEv1 := publish rEv {} k1 .normal
    let pEv2 := publish rEv pEv1.port k2 .normal
    let ka1 : Key := ⟨61, 1, 1⟩
    let ka2 : Key := ⟨61, 2, 1⟩
    let pAt1 := publish rAt {} ka1 .normal
    let pAt2 := publish rAt pAt1.port ka2 .normal
    Overflow.evict.evictsOnFull = true ∧
    Overflow.atomic.evictsOnFull = false ∧
    overflowAdmissible rMultiAt capNoAtomic = false ∧
    setup rMultiAt capNoAtomic = some ⟨61, .invalidArgument, .overflow⟩ ∧
    pEv2.code = .ok ∧ pEv2.exposed = [0] ∧ pEv2.port.queued = [⟨k2, 0⟩] ∧
    droppedOnEnqueue rEv pEv1.port [0] = [⟨k1, 0⟩] ∧
    pAt2.code = .resourceExhausted ∧ pAt2.exposed = [] ∧
    pAt2.port.queued = [⟨ka1, 0⟩] := by
  decide +kernel


/-! ## Exact delivery-mode support; capability alignment -/

/-- Where the binding implements the requested mode, the checked take is the held `takeNext`. -/
theorem takeNextChecked_supported (h : Handle) (s : Port) (i : Nat) (push : Bool) (ev : Signal)
    (b : Boundary) (ok : methodSupported h push = true) :
    takeNextChecked h s i push ev b = takeNext h s i push ev b := by
  simp [takeNextChecked, ok]

/-- At the binding boundary an unimplemented mode is `Unimplemented`, open or closed. -/
theorem takeNextChecked_unsupported_binding (h : Handle) (s : Port) (i : Nat) (push : Bool)
    (ev : Signal) (no : methodSupported h push = false) :
    takeNextChecked h s i push ev .binding = .error .unimplemented := by
  simp [takeNextChecked, no]

/-- At the Library boundary route lookup and receiver validation come first, then
`Unimplemented`; no state is returned. -/
theorem takeNextChecked_unsupported_library (h : Handle) (s : Port) (i : Nat) (push : Bool)
    (ev : Signal) (no : methodSupported h push = false) :
    takeNextChecked h s i push ev .library =
      if s.closed then .error .notFound
      else if !h.route.receivers.contains i then .error .invalidArgument
      else .error .unimplemented := by
  simp [takeNextChecked, no]

/-- A pull-only binding implements no push take. -/
theorem push_take_pull_only (h : Handle) (only : h.capability.methods = [.pull]) :
    methodSupported h true = false := by
  simp [methodSupported, only]

/-- On a known route served by pull, `activate` and `detachSink` keep their mandatory
`FailedPrecondition` with no state change (`req~utransport-owned-pull-activate-refused~1`,
`req~utransport-owned-pull-detach-refused~1`). -/
theorem controlChecked_pull_route (h : Handle) (s : Port) (b : Boundary) (cmd : Control)
    (c : Option Callback) (open_ : s.closed = false) (pull : h.route.delivery = .pull)
    (which : cmd = .activate ∨ cmd = .detach) :
    controlChecked h s b cmd c = (some .failedPrecondition, s) := by
  rcases which with rfl | rfl <;> simp [controlChecked, open_, pull]

/-- On a known route not served by pull, a binding without a push method answers `Unimplemented`
for `activate` and `detachSink` with no state change. -/
theorem controlChecked_no_push (h : Handle) (s : Port) (b : Boundary) (cmd : Control)
    (c : Option Callback) (open_ : s.closed = false) (served : h.route.delivery ≠ .pull)
    (no : methodSupported h true = false) (which : cmd = .activate ∨ cmd = .detach) :
    controlChecked h s b cmd c = (some .unimplemented, s) := by
  rcases which with rfl | rfl <;> simp [controlChecked, open_, served, no]

/-- Every other command is the held `control`. -/
theorem controlChecked_other (h : Handle) (s : Port) (b : Boundary) (cmd : Control)
    (c : Option Callback) (other : cmd ≠ .activate ∧ cmd ≠ .detach) :
    controlChecked h s b cmd c = control h s b cmd c := by
  simp [controlChecked, other.1, other.2]

/-- An admitted handle's capability implements its route's delivery method, so a non-pull route
always has a push method and a pull route a pull method. -/
theorem admitted_supports_route (h : Handle) :
    h.capability.methods.contains h.route.delivery := by
  have hs := h.admitted
  have hp : prepare h.route h.capability = none := by
    unfold setup at hs
    cases hp : prepare h.route h.capability with
    | none => rfl
    | some _ => simp [hp, Option.orElse] at hs
  have hu : unsupported h.route h.capability = none := by
    unfold prepare at hp
    cases hu : unsupported h.route h.capability with
    | none => rfl
    | some _ => simp [hu] at hp
  unfold unsupported at hu
  split at hu
  · simp at hu
  · split at hu
    · simp at hu
    · split at hu
      · simp at hu
      · rename_i hd
        simpa using hd

/-- Admission requires the route alignment to divide the capability
alignment, so every address aligned for the capability is aligned for the route, whether or not
the capability alignment is a power of two. -/
theorem unsupported_none_alignment_divides (r : Route) (c : Capability)
    (ok : unsupported r c = none) (a : Nat) (ha : a % c.alignment = 0) :
    a % r.alignment = 0 := by
  have hc : c.alignment % r.alignment = 0 := by
    unfold unsupported at ok
    repeat (split at ok; · simp at ok)
    simp_all
  exact Nat.mod_eq_zero_of_dvd
    (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hc) (Nat.dvd_of_mod_eq_zero ha))

namespace HammerFixA1

private def pullOnlyCap : Capability :=
  { storage := .owned, methods := [.pull], depth := 4, slots := 4, maxBytes := 256, alignment := 8
    policies := [.refuse], backingBytes := 4096, writable := 256 }
private def pullRoute : Route :=
  { number := 1, source := ⟨"ecua", 1, 1, 1, 0x8000⟩, storage := .owned, delivery := .pull
    depth := 2, slots := 2, maxBytes := 64, alignment := 8, receivers := [0], policy := .refuse
    paths := [{ path := .send, complement := [] }] }
private def pullHandle : Handle := ⟨pullRoute, pullOnlyCap, by decide⟩

/-- Regression on the fixture: a push take on the pull-only binding answers
`Unimplemented` open or closed, the pull take is unchanged, and a pull route's detach keeps
`FailedPrecondition`. -/
theorem h2_01_checked_take_regression :
    takeNextChecked pullHandle {} 0 true .normal .binding = .error .unimplemented ∧
    takeNextChecked pullHandle { closed := true } 0 true .normal .binding =
      .error .unimplemented ∧
    takeNextChecked pullHandle {} 0 false .normal .binding = .ok (none, {}) ∧
    (controlChecked pullHandle { sink := some 7, startup := false } .binding .detach).1 =
      some .failedPrecondition :=
  ⟨rfl, rfl, rfl, rfl⟩

end HammerFixA1

/-! ### `Adapter.deposit` and `Adapter.reasons` universal characterizations -/

/-- Depositing a Classic-side message issues fresh identity `a.next` targeting `.toFrame`
with no bound frame route, leaving ended IDs and copy/allocation counters unchanged. -/
theorem adapter_deposit_classic (a : Adapter.Ledger) (m : Message) :
    let d := Adapter.deposit a .classic m
    d.next = a.next + 1 ∧
    d.live.lookup a.next = some ⟨.toFrame, none, m⟩ ∧
    d.ended = a.ended ∧
    d.copies = a.copies ∧
    d.allocations = a.allocations := by
  simp [Adapter.deposit]

/-- Depositing a frame-side message issues fresh identity `a.next` targeting `.toClassic`
bound to `some h.route`, leaving ended IDs and copy/allocation counters unchanged. -/
theorem adapter_deposit_frame (a : Adapter.Ledger) (h : Handle) (m : Message) :
    let d := Adapter.deposit a (.frame h) m
    d.next = a.next + 1 ∧
    d.live.lookup a.next = some ⟨.toClassic, some h.route, m⟩ ∧
    d.ended = a.ended ∧
    d.copies = a.copies ∧
    d.allocations = a.allocations := by
  simp [Adapter.deposit]

/-- `Adapter.deposit` does not alter lookup at any identity other than the fresh `a.next`. -/
theorem adapter_deposit_preserves_other (a : Adapter.Ledger) (src : Adapter.Source)
    (m : Message) (j : Nat) (hNe : j ≠ a.next) :
    (Adapter.deposit a src m).live.lookup j = a.live.lookup j := by
  have hBeq : (j == a.next) = false := beq_eq_false_iff_ne.mpr hNe
  cases src <;> simp [Adapter.deposit, List.lookup_cons, hBeq]

/-- Every `Adapter.deposit` prepends exactly one live entry, incrementing `live.length` by `1`. -/
theorem adapter_deposit_live_length (a : Adapter.Ledger) (src : Adapter.Source) (m : Message) :
    (Adapter.deposit a src m).live.length = a.live.length + 1 := by
  cases src <;> simp [Adapter.deposit]

/-- When `m` is valid on a serialized route and at least one supporting offer declares `copies ≥ 1`
and `allocations ≥ 1` (exact boundary `1`), `Adapter.reasons` is empty. -/
theorem adapter_reasons_empty_of_valid_offer (h : Handle) (d : Adapter.Direction) (m : Message)
    (o : Adapter.Offer) (offers : List Adapter.Offer) (hVal : m.valid = true)
    (hSer : h.route.wire = .serialized) (hMem : o ∈ offers)
    (hSup : Adapter.supports h d m o = true) (hCop : 1 ≤ o.copies)
    (hAlloc : 1 ≤ o.allocations) :
    Adapter.reasons h d m offers = [] := by
  have hShapeMem : o ∈ offers.filter (Adapter.supports h d m) :=
    List.mem_filter.mpr ⟨hMem, hSup⟩
  have hShapeNe : (offers.filter (Adapter.supports h d m)).isEmpty = false := by
    cases hf : offers.filter (Adapter.supports h d m) with
    | nil => simp [hf] at hShapeMem
    | cons _ _ => rfl
  have hCopMem : o ∈ (offers.filter (Adapter.supports h d m)).filter (·.copies ≥ 1) :=
    List.mem_filter.mpr ⟨hShapeMem, by simpa using hCop⟩
  have hCopNe :
      ((offers.filter (Adapter.supports h d m)).filter (·.copies ≥ 1)).isEmpty = false := by
    cases hf : (offers.filter (Adapter.supports h d m)).filter (·.copies ≥ 1) with
    | nil => simp [hf] at hCopMem
    | cons _ _ => rfl
  have hAnyAlloc :
      ((offers.filter (Adapter.supports h d m)).filter (·.copies ≥ 1)).any
        (·.allocations ≥ 1) = true := by
    rw [List.any_eq_true]
    exact ⟨o, hCopMem, by simpa using hAlloc⟩
  simp only [Adapter.reasons, hVal, hSer, beq_self_eq_true, ↓reduceIte, hShapeNe, hCopNe,
    hAnyAlloc, Bool.not_true, Bool.false_eq_true, List.nil_append]

/-- `.invalid` belongs to `Adapter.reasons` iff `m.valid = false`. -/
theorem adapter_reasons_invalid_mem (h : Handle) (d : Adapter.Direction) (m : Message)
    (offers : List Adapter.Offer) :
    Adapter.Reason.invalid ∈ Adapter.reasons h d m offers ↔ m.valid = false := by
  unfold Adapter.reasons
  cases hv : m.valid with
  | true =>
    simp only [↓reduceIte, List.nil_append, List.mem_append]
    constructor
    · intro hMem
      rcases hMem with hNat | hOff
      · split at hNat <;> simp at hNat
      · repeat' split at hOff <;> simp at hOff
    · intro hF; cases hF
  | false =>
    simp

/-- `.native d` belongs to `Adapter.reasons` iff the route's wire is not `.serialized`. -/
theorem adapter_reasons_native_mem (h : Handle) (d : Adapter.Direction) (m : Message)
    (offers : List Adapter.Offer) :
    Adapter.Reason.native d ∈ Adapter.reasons h d m offers ↔ h.route.wire ≠ .serialized := by
  unfold Adapter.reasons
  cases hw : h.route.wire with
  | serialized =>
    simp only [hw, beq_self_eq_true, ↓reduceIte, List.append_nil, List.mem_append]
    constructor
    · intro hMem
      rcases hMem with hInv | hOff
      · split at hInv <;> simp at hInv
      · repeat' split at hOff <;> simp at hOff
    · intro hNe; exact absurd rfl hNe
  | native id sz al =>
    have hNe : (Wire.native id sz al == .serialized) = false := rfl
    simp [hw, hNe]

/-- On a valid serialized route with no supporting offer, `Adapter.reasons` reports exactly
`[.unsupported h.route.number m.kind m.encoding]`. -/
theorem adapter_reasons_unsupported (h : Handle) (d : Adapter.Direction) (m : Message)
    (offers : List Adapter.Offer) (hVal : m.valid = true) (hSer : h.route.wire = .serialized)
    (hNone : ∀ o ∈ offers, Adapter.supports h d m o = false) :
    Adapter.reasons h d m offers = [.unsupported h.route.number m.kind m.encoding] := by
  have hEmpty : offers.filter (Adapter.supports h d m) = [] := by
    rw [List.filter_eq_nil_iff]
    intro o ho
    simp [hNone o ho]
  simp [Adapter.reasons, hVal, hSer, hEmpty]

/-- Exact `copies = 0` boundary: when a supporting offer exists on a valid serialized route but
every supporting offer has `copies = 0`, `Adapter.reasons` reports `[.undeclaredCopy]`. -/
theorem adapter_reasons_zero_copies (h : Handle) (d : Adapter.Direction) (m : Message)
    (o : Adapter.Offer) (offers : List Adapter.Offer) (hVal : m.valid = true)
    (hSer : h.route.wire = .serialized) (hMem : o ∈ offers)
    (hSup : Adapter.supports h d m o = true)
    (hZero : ∀ x ∈ offers, Adapter.supports h d m x = true → x.copies = 0) :
    Adapter.reasons h d m offers = [.undeclaredCopy] := by
  have hShapeMem : o ∈ offers.filter (Adapter.supports h d m) :=
    List.mem_filter.mpr ⟨hMem, hSup⟩
  have hShapeNe : (offers.filter (Adapter.supports h d m)).isEmpty = false := by
    cases hf : offers.filter (Adapter.supports h d m) with
    | nil => simp [hf] at hShapeMem
    | cons _ _ => rfl
  have hCopEmpty : (offers.filter (Adapter.supports h d m)).filter (·.copies ≥ 1) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    obtain ⟨hxMem, hxSup⟩ := List.mem_filter.mp hx
    have hz := hZero x hxMem hxSup
    simp [hz]
  simp [Adapter.reasons, hVal, hSer, hShapeNe, hCopEmpty]

/-- Exact `allocations = 0` boundary: when a supporting offer with `copies ≥ 1` exists on a valid
serialized route but every copy-capable supporting offer has `allocations = 0`, `Adapter.reasons`
reports `[.undeclaredAllocation]`. -/
theorem adapter_reasons_zero_allocations (h : Handle) (d : Adapter.Direction) (m : Message)
    (o : Adapter.Offer) (offers : List Adapter.Offer) (hVal : m.valid = true)
    (hSer : h.route.wire = .serialized) (hMem : o ∈ offers)
    (hSup : Adapter.supports h d m o = true) (hCop : 1 ≤ o.copies)
    (hZero : ∀ x ∈ offers, Adapter.supports h d m x = true → 1 ≤ x.copies → x.allocations = 0) :
    Adapter.reasons h d m offers = [.undeclaredAllocation] := by
  have hShapeMem : o ∈ offers.filter (Adapter.supports h d m) :=
    List.mem_filter.mpr ⟨hMem, hSup⟩
  have hShapeNe : (offers.filter (Adapter.supports h d m)).isEmpty = false := by
    cases hf : offers.filter (Adapter.supports h d m) with
    | nil => simp [hf] at hShapeMem
    | cons _ _ => rfl
  have hCopMem : o ∈ (offers.filter (Adapter.supports h d m)).filter (·.copies ≥ 1) :=
    List.mem_filter.mpr ⟨hShapeMem, by simpa using hCop⟩
  have hCopNe :
      ((offers.filter (Adapter.supports h d m)).filter (·.copies ≥ 1)).isEmpty = false := by
    cases hf : (offers.filter (Adapter.supports h d m)).filter (·.copies ≥ 1) with
    | nil => simp [hf] at hCopMem
    | cons _ _ => rfl
  have hNoAlloc :
      ((offers.filter (Adapter.supports h d m)).filter (·.copies ≥ 1)).any
        (·.allocations ≥ 1) = false := by
    rw [List.any_eq_false]
    intro x hx
    obtain ⟨hxShape, hxCop⟩ := List.mem_filter.mp hx
    obtain ⟨hxMem, hxSup⟩ := List.mem_filter.mp hxShape
    have hCopNat : 1 ≤ x.copies := by simpa using hxCop
    have hz := hZero x hxMem hxSup hCopNat
    simp [hz]
  simp only [Adapter.reasons, hVal, hSer, beq_self_eq_true, ↓reduceIte, hShapeNe, hCopNe,
    hNoAlloc, Bool.not_false, Bool.false_eq_true, List.nil_append]

/-- Combined refusal ordering: an invalid message on a non-serialized route with empty offers
reports `[.invalid, .native d, .unsupported h.route.number m.kind m.encoding]` in exact order. -/
theorem adapter_reasons_combined_order (h : Handle) (d : Adapter.Direction) (m : Message)
    (hInv : m.valid = false) (hNat : h.route.wire ≠ .serialized) :
    Adapter.reasons h d m [] =
      [.invalid, .native d, .unsupported h.route.number m.kind m.encoding] := by
  have hBeq : (h.route.wire == .serialized) = false := beq_eq_false_iff_ne.mpr hNat
  simp [Adapter.reasons, hInv, hBeq]

end UPProtocol.Transport
