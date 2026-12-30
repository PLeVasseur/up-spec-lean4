import UPProtocol.Spec.Wires.Lease
import UPProtocol.Thm.Wires.Native

/-!
# Lease-limited interpretation, transmission and deadlines

## Main definitions
`readField` checks live generation, layout identity, and field identity without comparing padding
bytes. `advance` and `settleNested` judge acceptance events and distinct nested waits.

## Main theorems
`no_copy_on_precheck_failure`, `direct_read_from_arrival`, `copy_origin_bound` and
`retained_read_source_independent` bind every view to the judged arrival and every private image
to its admitted source; `issueJudged_spec` gates every held lease issued outside `borrow` on the
neutral Value judgement of its image; `reachable_forwarding_aligned` lands protected forwarding
at `A`.
`released_unreadable`, `exact_tie`, `nested_wait_enclosing_immutable`,
`aged_reply_no_view_call_pending`, `read_field_padding_invariant`,
`read_in_store_padding_invariant`, `rejected_setup_no_write`, `rejected_setup_no_prepare`,
and `prepared_reachable_sent_from_producer` cover release, clock boundaries, nested waits,
response age, padding independence, and route-prepared transmission.

## up-spec References
* up-l1/wires/e2e-profile-v1/native-profile-v1.adoc
  (req~wire-e2e-native-profile-v1~2, req~sdk-native-protected-maximum~1)
* up-l1/wires/e2e-profile-v1/common-header-and-crc.adoc (req~wire-e2e-common-profile-v1~1)
* up-l1/wires/native/frame-return-and-examples.adoc
  (req~wire-native-frame-returned-at-most-once~1)
* up-l1/wires/native/frame-return-and-examples.adoc (req~wire-native-view-lifetime~2)
* up-l1/wires/native/bounded-execution-and-deadlines.adoc
  (req~wire-native-deadline-acceptance-events~4, req~wire-native-rpc-ttl-wall-clock~2)
* up-l1/wires/native/payload-types.adoc
  (req~wire-native-padding-meaningless~1, req~wire-native-padding-view-independent~1,
  req~wire-native-padding-comparison-independent~1,
  req~wire-native-padding-equality-independent~1)
* up-l1/wires/native/layout-and-abi.adoc
  (req~wire-native-prepare-agreed-only~1, req~wire-native-prepare-agreed-layout-identity~1,
  req~wire-native-checks-own~1, req~wire-native-agreement-fixed~1)
* up-l1/wires/native/in-place-and-bounds.adoc
  (req~wire-native-copy-route-identity-validation-before-exposure~3,
  req~wire-native-carrier-crossing-alignment-preserved~1)
* up-l1/wires/native/frame-return-and-examples.adoc (req~wire-native-receive-view~1)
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

/-- (`req~wire-native-deadline-acceptance-events~4`): a shutdown notice is a
notification, not a terminating event, so a timely bounded wait stays pending. -/
theorem advance_shutdown_keeps_pending (op : Bound .monotonic) (ttl : Option (Bound .wall))
    (live : (Wait.bounded op ttl).live = true) :
    advance (.bounded op ttl) .shutdown = .pending := by
  simp [advance, live]

/-- (`req~wire-native-idle-waits-wake-safe~1`): an idle wait still observes shutdown. -/
theorem idle_shutdown_observed : advance .idle .shutdown = .cancelled := by
  simp [advance, Wait.live]

/-- A shutdown notice after the deadline (`t > D`) finds the operation expired. -/
theorem late_shutdown_expires (a b : Nat) (ttl : Option (Bound .wall)) (late : a < b) :
    advance (.bounded ⟨a,some b⟩ ttl) .shutdown = .expired := by
  simp [advance,Wait.live,timely,isWithinDeadline,Nat.not_le.mpr late]

/-- A shutdown notice does not fix the commitment point of a timely bounded wait: the next
event is judged exactly as if the notice had not been recorded, so a later cancellation,
terminal failure, acceptance or expiry still commits. -/
theorem shutdown_then_next (op : Bound .monotonic) (ttl : Option (Bound .wall))
    (live : (Wait.bounded op ttl).live = true) (w : Wait) (s : Signal) :
    settle (settle .pending (.bounded op ttl) .shutdown) w s = advance w s := by
  simp [settle, advance_shutdown_keeps_pending op ttl live]

/-- The first terminating event stands: no later event, cancellation included,
changes a committed outcome. -/
theorem settle_preserves (p : Progress) (w : Wait) (s : Signal) (done : p ≠ .pending) :
    settle p w s = p := by
  simp [settle, done]

/-- (`req~wire-native-deadline-acceptance-events~4`): a terminal send failure while
still pending and timely (`t ≤ D`, equality included) commits `failed`. -/
theorem send_failure_timely (a t : Nat) (ok : t ≤ a) :
    advance (.bounded ⟨a, some t⟩ none) .sendFailure = .failed ∧
    (advance (.bounded ⟨a, some t⟩ none) .sendFailure).isFailed = true := by
  simp [advance, Wait.live, timely, isWithinDeadline, ok, Progress.isFailed]

/-- A terminal send failure observed strictly after the deadline expires instead. -/
theorem late_send_failure_expires (a b : Nat) (ttl : Option (Bound .wall)) (late : a < b) :
    advance (.bounded ⟨a, some b⟩ ttl) .sendFailure = .expired := by
  simp [advance, Wait.live, timely, isWithinDeadline, Nat.not_le.mpr late]

/-- (`req~wire-native-deadline-acceptance-events~4`): awaited peer loss while pending
and timely (`t ≤ D`) commits `reportedLoss` (in the `failed` outcome class) immediately, rather
than waiting for expiry at `D`. -/
theorem peer_loss_timely (a t : Nat) (ok : t ≤ a) :
    advance (.bounded ⟨a, some t⟩ none) .peerLoss = .reportedLoss ∧
    (advance (.bounded ⟨a, some t⟩ none) .peerLoss).isFailed = true := by
  simp [advance, Wait.live, timely, isWithinDeadline, ok, Progress.isFailed]

/-- Peer loss observed strictly after `D` or on a failed clock read expires. -/
theorem late_peer_loss_expires (a b : Nat) (ttl : Option (Bound .wall)) (late : a < b) :
    advance (.bounded ⟨a, some b⟩ ttl) .peerLoss = .expired ∧
    advance (.bounded ⟨a, none⟩ ttl) .peerLoss = .expired := by
  simp [advance, Wait.live, timely, isWithinDeadline, Nat.not_le.mpr late]

/-- Once committed as `failed` or `reportedLoss`, no later acceptance, cancellation,
or timer event changes the committed failure outcome. -/
theorem failed_outcome_immutable (w : Wait) (s : Signal) :
    settle .failed w s = .failed ∧ settle .reportedLoss w s = .reportedLoss := by
  simp [settle]

/-- (`req~wire-native-deadline-acceptance-events~4`): if the enclosing operation has already
committed (`enclosing ≠ .pending`), no outcome of a distinct nested capacity/overflow wait
reopens or alters it. -/
theorem nested_wait_enclosing_immutable (enclosing : Progress) (w : Wait) (nested : Progress)
    (done : enclosing ≠ .pending) :
    settleNested enclosing w nested = enclosing := by
  cases nested <;> simp [settleNested, settle, done]

/-- (`req~wire-native-deadline-acceptance-events~4`): when a nested capacity/overflow wait
expires (or fails) while the enclosing operation is still pending and timely, the enclosing
operation commits `failed` (as its send failure), not expiry. -/
theorem nested_expiry_becomes_enclosing_send_failure (w : Wait) (live : w.live = true) :
    settleNested .pending w .expired = .failed ∧
    (settleNested .pending w .expired).isFailed = true := by
  simp [settleNested, settle, advance, live, Progress.isFailed]

/-- (`req~wire-native-deadline-acceptance-events~4`): if the enclosing wait is already past
its own deadline when a nested wait ends in expiry, the enclosing operation commits `expired`. -/
theorem nested_expiry_after_enclosing_deadline_expires (w : Wait) (dead : w.live = false) :
    settleNested .pending w .expired = .expired := by
  simp [settleNested, settle, advance, dead]

/-- (`req~wire-native-deadline-acceptance-events~4`): when a nested capacity/overflow wait
ends in `cancelled` while the enclosing operation is pending and timely, the enclosing
operation commits `cancelled`. -/
theorem nested_cancel_becomes_enclosing_cancel (w : Wait) (live : w.live = true) :
    settleNested .pending w .cancelled = .cancelled := by
  simp [settleNested, settle, advance, live]

/-- (`req~wire-native-deadline-acceptance-events~4`): a nested capacity grant alone leaves
the live enclosing operation pending for its own acceptance event. -/
theorem nested_grant_keeps_enclosing_pending (w : Wait) (live : w.live = true) :
    settleNested .pending w .success = .pending := by
  simp [settleNested, settle, advance, live]

/-- A late observation or failed required clock expires a pending outer operation on
every nested outcome, including a grant or continued waiting. -/
theorem nested_dead_expires (w : Wait) (dead : w.live = false) (inner : Progress) :
    settleNested .pending w inner = .expired := by
  cases inner <;> simp [settleNested, settle, advance, dead]

/-- Both deadline domains fail closed independently of the nested result. -/
theorem nested_clock_expiry (d t wall : Nat) (late : d < t) (inner : Progress) :
    settleNested .pending (.bounded ⟨d,some t⟩ none) inner = .expired ∧
    settleNested .pending (.bounded ⟨d,none⟩ none) inner = .expired ∧
    settleNested .pending (.bounded ⟨d,some d⟩ (some ⟨wall,none⟩)) inner = .expired := by
  refine ⟨nested_dead_expires _ ?_ _, nested_dead_expires _ ?_ _, nested_dead_expires _ ?_ _⟩
  all_goals simp [Wait.live, timely, isWithinDeadline, Nat.not_le.mpr late]

variable {m : Mode} {a : Agreement} {f : Frame}

/-- A staged report binds the extent to exactly the bytes used by the wire. -/
theorem inspect_admission (m : Mode) (a : Agreement) (f : Frame) (gate : Screened m a f) :
    (inspectArrival m a f gate).admission =
      (precopy m a f).toOption.map (fun x => (x, f.packet.bytes)) := by
  unfold inspectArrival
  cases precopy m a f with
  | error why => cases m <;> cases why <;> rfl
  | ok => rfl

/-- The staged extent is recorded exactly when pre-copy admission passed. -/
theorem inspect_staged (m : Mode) (a : Agreement) (f : Frame) (gate : Screened m a f) :
    (inspectArrival m a f gate).staged = (precopy m a f).toOption := by
  simp only [Report.staged, inspect_admission]
  cases precopy m a f <;> rfl

/-- A protected image requires the identifier verdict of the original common screen. -/
theorem screened_image (m : Mode) (a : Agreement) (f : Frame) (p : Plan)
    (time : Unit → Bool) (late : Unit → Refusal) (x : AdmittedExtent) (bs : Bytes)
    (ok : (screened m a f p time late).admission = some (x, bs)) :
    precopy m a f = .ok x ∧ bs = f.packet.bytes ∧
      f.packet.present = true ∧ f.packet.encoding = a.encoding := by
  unfold screened at ok
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i checked
  obtain ⟨_, _, id, _⟩ := (Rpc.screen_eq_checked ..).mp checked
  simp only [inspect_admission] at ok
  cases h : precopy m a f <;> simp_all [Except.toOption]

/-- Even with a missing writer and a simultaneous identifier match, a header-only response
cannot post a writer debit. This includes selector ties on a zero-size route. -/
theorem screened_header_no_writer (c : Rpc.Client) (t : Rpc.Tenure) (a : Agreement)
    (f : Frame) (time : Unit → Bool) (late : Unit → Refusal) (x : AdmittedExtent)
    (br : x.branch f.packet.bytes = .headerOnly)
    (ok : (screened (.reply c t) a f c.plan time late).staged = some x) :
    let r := screened (.reply c t) a f c.plan time late
    r.charge ≠ some (Rpc.debit c.plan.key .writer) ∧ r.plainWriter = none := by
  have wire : (verifyReplyWire c a f.packet).outcome ≠ .error .writer ∧
      (verifyReplyWire c a f.packet).plainWriter = none := by
    unfold verifyReplyWire
    simp only [Id.run, pure, reject]
    repeat' split
    all_goals first
      | (simp; done)
      | (rcases unboundFault c.plan (field f.packet.bytes 0 4) with _ | _ <;> simp)
  obtain ⟨⟨y,bs⟩, e, rfl⟩ := Option.map_eq_some_iff.mp ok
  have pre := (screened_image _ _ _ _ _ _ _ _ e).1
  have post : postcopy (.reply c t) a f y f.packet.bytes = .ok .headerOnly := by
    simp [postcopy,br]
    rfl
  unfold screened at e ⊢
  dsimp only at e ⊢
  split at e <;> try contradiction
  simp only [inspectArrival, pre, post, wireCheck]
  cases hf : (verifyReplyWire c a f.packet).outcome with
  | error why =>
    have bad : why ≠ .writer := fun he => wire.1 (he ▸ hf)
    cases why <;> simp_all [callCause, Rpc.Failure.chargesFrame, Rpc.debit]
  | ok => simp [wire.2]

/-- Admission of any timed arrival implies the same pre-copy result, acquired bytes and
encoding. A failed reply correlation or clock cannot issue such evidence. -/
theorem assess_image (m : Mode) (a : Agreement) (f : Frame) (now : Option Nat)
    (op : Unit → Bool) (created ttl : Option Nat) (x : AdmittedExtent) (bs : Bytes)
    (ok : (assessWithAge m a f now op created ttl).admission = some (x, bs)) :
    precopy m a f = .ok x ∧ bs = f.packet.bytes ∧
      f.packet.present = true ∧ f.packet.encoding = a.encoding := by
  cases m with
  | plain =>
    simp only [assessWithAge, assess] at ok
    split at ok
    · rw [inspect_admission] at ok
      cases h : precopy .plain a f with
      | error => simp [h, Except.toOption] at ok
      | ok y =>
        simp [h, Except.toOption] at ok
        exact ⟨congrArg Except.ok ok.1, ok.2.symm, plain_precopy_encoding a f y h⟩
    · contradiction
  | ingress t => exact screened_image _ _ _ t.plan op (fun _ => .deadline) _ _ ok
  | reply c tie =>
    simp only [assessWithAge, timedReply] at ok
    split at ok
    · contradiction
    · dsimp only at ok
      exact screened_image _ _ _ _ _ _ _ _ ok

/-- A staged report carries exactly the original successful classification. -/
theorem assess_staged (m : Mode) (a : Agreement) (f : Frame) (now : Option Nat)
    (op : Unit → Bool) (created ttl : Option Nat) (x : AdmittedExtent)
    (h : (assessWithAge m a f now op created ttl).staged = some x) :
    precopy m a f = .ok x := by
  obtain ⟨⟨y,bs⟩, e, rfl⟩ := Option.map_eq_some_iff.mp h
  exact (assess_image m a f now op created ttl y bs e).1

/-- A pre-copy refusal yields a refused report. -/
theorem assess_precopy_error (m : Mode) (a : Agreement) (f : Frame) (now : Option Nat)
    (op : Unit → Bool) (created ttl : Option Nat) (why : Refusal)
    (fail : precopy m a f = .error why) :
    (assessWithAge m a f now op created ttl).outcome.toOption = none := by
  cases m <;> simp only [assessWithAge, assess, timedReply, screened] <;>
    (repeat' split) <;>
    simp_all [reject, inspectArrival, Except.toOption]
  cases why <;> rfl

/-- The original transaction establishes access. Issuing a view need not run it again. -/
theorem View.allowed (v : View m a f) : permitted a.path a f = true := by
  cases h : precopy m a f with
  | ok x => exact (precopy_ok_access _ _ _ x h).2
  | error why =>
    have e := assess_precopy_error m a f (wallReading v.wait) (fun _ => eventOK m v.wait)
      v.created v.ttl why h
    rw [v.issued, v.checked] at e
    contradiction

/-- Direct views require both sufficient writer integrity and bilateral reader/service equality. -/
theorem direct_trust (t : Trust) (v : View m a f) (path : a.path = .direct t) :
    (∃ w, t.writerLevel = some w ∧ t.readerLevel ≤ w) ∧
    (t.bilateral = true → t.readerLevel = t.serviceLevel) := by
  have ok := v.allowed
  simp [permitted,path, Trust.eligible] at ok
  cases h : t.writerLevel <;> simp [h] at ok <;> grind

/-- A private destination cannot overlap any byte of the admitted source allocation. -/
theorem private_disjoint (v : View m a f) (d n : Nat) (priv b : Bool)
    (path : a.path = .copy d n priv b) :
    priv = true ∧ b = true ∧
    d ≠ f.base ∧ (d + n ≤ f.base ∨ f.base + f.capacity ≤ d) := by
  have ok := v.allowed
  simp [path,permitted] at ok
  exact ⟨ok.1.1.1,ok.1.1.2,ok.2.2.1,ok.2.2.2.2.2⟩

/-- A copy view is never backed by the null address. -/
theorem private_non_null (v : View m a f) (d n : Nat) (priv b : Bool)
    (path : a.path = .copy d n priv b) : d ≠ 0 := by
  have ok := v.allowed
  simp [path,permitted] at ok
  exact ok.2.1

/-- Every image includes the actual identifier and presence verdict, even on a tie. -/
theorem CopyWitness.encoding (cw : CopyWitness m a f) :
    f.packet.present = true ∧ f.packet.encoding = a.encoding := by
  obtain ⟨_, _, _, _, h⟩ := cw.issued
  exact (assess_image _ _ _ _ _ _ _ _ _ h).2.2

/-- A copy witness never substitutes an image for the judged arrival. -/
theorem CopyWitness.origin (cw : CopyWitness m a f) : cw.image = f.packet.bytes := by
  obtain ⟨_, _, _, _, h⟩ := cw.issued
  exact (assess_image _ _ _ _ _ _ _ _ _ h).2.1

/-- Every image inherits the pre-copy verdict for its own generation. -/
theorem CopyWitness.admitted (cw : CopyWitness m a f) : precopy m a f = .ok cw.extent := by
  obtain ⟨_, _, _, _, h⟩ := cw.issued
  exact (assess_image _ _ _ _ _ _ _ _ _ h).1

/-- Neither a missing identifier nor a mismatched one permits a private witness. -/
theorem acquire_private_no_encoding
    (bad : f.packet.present = false ∨ f.packet.encoding ≠ a.encoding)
    (r : Report) {now created ttl : Option Nat} {op : Unit → Bool}
    (issued : assessWithAge m a f now op created ttl = r) :
    acquirePrivate m a f r issued = none := by
  cases acquirePrivate m a f r issued with
  | none => rfl
  | some cw => have valid := cw.encoding; grind

/-- No private image exists after a pre-copy refusal. -/
theorem acquire_private_none_of_error (m : Mode) (a : Agreement) (f : Frame) (why : Refusal)
    (fail : precopy m a f = .error why) (r : Report) {now created ttl : Option Nat}
    {op : Unit → Bool} (issued : assessWithAge m a f now op created ttl = r) :
    acquirePrivate m a f r issued = none := by
  cases acquirePrivate m a f r issued with
  | none => rfl
  | some cw => have ok := cw.admitted; rw [fail] at ok; contradiction

/-- A direct route never has a private image. -/
theorem acquire_private_direct (m : Mode) (a : Agreement) (f : Frame) (t : Trust)
    (path : a.path = .direct t) (r : Report) {now created ttl : Option Nat}
    {op : Unit → Bool} (issued : assessWithAge m a f now op created ttl = r) :
    acquirePrivate m a f r issued = none := by
  cases acquirePrivate m a f r issued with
  | none => rfl
  | some cw => obtain ⟨_, _, e⟩ := cw.route; rw [path] at e; contradiction

/-- The private witness is taken directly from this report, including any staged header. -/
theorem acquire_private_admission (r : Report) {now created ttl : Option Nat}
    {op : Unit → Bool} (issued : assessWithAge m a f now op created ttl = r)
    (cw : CopyWitness m a f) (h : acquirePrivate m a f r issued = some cw) :
    r.admission = some (cw.extent, cw.image) := by
  unfold acquirePrivate at h
  split at h
  · cases h; assumption
  · contradiction

/-- Without an image there is neither staging nor copying. -/
theorem copy_trace_none (r : Report) :
    copyTrace (m := m) (a := a) (f := f) r none = ([], []) := by
  unfold copyTrace
  split <;> simp_all

/-- `no_copy_on_precheck_failure`: when the neutral pre-copy
admission refuses the arrival (bad generation-bound storage, short or over-long extent, missing
or wrong writer of a definite Value, misaligned judged storage), no private image is made, no
header is staged, no payload is copied and no view is issued. -/
theorem no_copy_on_precheck_failure (m : Mode) (a : Agreement) (f : Frame) (w : Wait)
    (created ttl : Option Nat) (why : Refusal) (fail : precopy m a f = .error why) :
    let acq := borrow m a f w created ttl
    acq.image = none ∧ acq.staging = [] ∧ acq.copies = [] ∧ acq.loan = none := by
  have hi : (borrow m a f w created ttl).image = none := by
    simp [borrow, acquire_private_none_of_error m a f why fail]
  have hErr := assess_precopy_error m a f (wallReading w) (fun _ => eventOK m w) created ttl
    why fail
  refine ⟨hi, ?_, ?_, ?_⟩
  · simp [borrow, acquire_private_none_of_error m a f why fail, copy_trace_none]
  · simp [borrow, acquire_private_none_of_error m a f why fail, copy_trace_none]
  · simp only [borrow]
    split
    · rename_i _ _ _ accepted _
      rw [accepted] at hErr
      contradiction
    · rfl

/-- On a direct route a lease holds exactly the
arrival's bytes under the arrival's storage key, with no image, staging or copy, so every
field read through it comes from the arrival frame (`req~wire-native-receive-view~1`). -/
theorem direct_read_from_arrival (m : Mode) (a : Agreement) (f : Frame) (w : Wait)
    (created ttl : Option Nat) (t : Trust) (path : a.path = .direct t) (v : View m a f)
    (l : Lease) (hl : (borrow m a f w created ttl).loan = some (v, l)) :
    l.bytes = f.packet.bytes ∧ l.identity = key f a.path ∧
      (borrow m a f w created ttl).image = none ∧ (borrow m a f w created ttl).copies = [] := by
  refine ⟨?_, ?_, by simp [borrow, acquire_private_direct m a f t path],
    by simp [borrow, acquire_private_direct m a f t path, copy_trace_none]⟩
  all_goals
    simp only [borrow] at hl
    split at hl
    · rename_i shape x bs _ admitted
      have bound := (assess_image m a f _ _ _ _ x bs admitted).2.1
      split at hl
      · cases hl; first | exact bound | rfl
      · contradiction
    · contradiction

/-- `copy_origin_bound`: a copy-route image exists only after the
pre-copy admission passed on the original storage; it is exactly the source's admitted extent,
bounded by the reserved capacity; it is the single private pass (header staging on an
equal-extent response, otherwise one payload copy); and any lease reads only that image. -/
theorem copy_origin_bound (m : Mode) (a : Agreement) (f : Frame) (w : Wait)
    (created ttl : Option Nat) (cw : CopyWitness m a f)
    (h : (borrow m a f w created ttl).image = some cw) :
    cw.image = f.packet.bytes ∧ precopy m a f = .ok cw.extent ∧
      f.packet.bytes.length ≤ cw.capacity ∧
      (borrow m a f w created ttl).staging ++ (borrow m a f w created ttl).copies =
        [f.packet.bytes.length] ∧
      ∀ v l, (borrow m a f w created ttl).loan = some (v, l) → l.bytes = cw.image := by
  obtain ⟨priv, rf, hpath⟩ := cw.route
  have hperm := precopy_ok_access m a f cw.extent cw.admitted
  have hcap : f.packet.bytes.length ≤ cw.capacity := by
    have hp := hperm.2
    simp only [hpath, permitted, Bool.and_eq_true, decide_eq_true_eq] at hp
    exact hp.2.2.2.2.1
  simp only [borrow] at h
  have adm := acquire_private_admission _ _ cw h
  refine ⟨cw.origin, cw.admitted, hcap, ?_, ?_⟩
  · simp only [borrow, h, copyTrace, Report.staged, adm]
    cases cw.extent <;> simp [cw.origin]
  · intro v l hl
    simp only [borrow, adm] at hl
    split at hl
    · rename_i eq
      cases eq
      split at hl
      · cases hl; rfl
      · contradiction
    · contradiction

/-- A retained lease keeps the image it was issued with: a later mutation of the shared source
(any frame with the same allocation and generation) changes no field read through it. -/
theorem retained_read_source_independent {f f' : Frame} (v : View m a f) (v' : View m a f')
    (l : Lease) (same : key f a.path = key f' a.path) (name : List String) (i : Nat) :
    readField v l name i = readField v' l name i := by
  unfold readField
  rw [same]

/-- `assessWithAge` agrees with `assess` whenever no response-age inputs are supplied. -/
theorem assess_with_age_default (m : Mode) (a : Agreement) (f : Frame) (now : Option Nat)
    (op : Unit → Bool) :
    assessWithAge m a f now op none none = assess m a f now op := by
  cases m <;> rfl

/-- A late reply never yields an accepted shape, regardless of response-age inputs. -/
theorem late_no_result_with_age (c : Rpc.Client) (t : Rpc.Tenure) (a : Agreement) (f : Frame)
    (now : Nat) (op : Unit → Bool) (created ttl : Option Nat) (late : c.deadline < now) :
    (timedReply c t a f (some now) op created ttl).outcome.toOption = none := by
  unfold timedReply
  split
  · rfl
  have v : Rpc.timeVerdict c.deadline ⟨some now, created, ttl, op ()⟩ = .callExpired := by
    simp [Rpc.timeVerdict, isWithinDeadline, Nat.not_le.mpr late]
  cases h : member c.plan f.packet.sender <;>
    simp [screened_missing, screened_expired, v, h, reject, Except.toOption]

/-- `borrow` always reports the exact `assessWithAge` result on the arrival `f`. -/
theorem borrow_report (m : Mode) (a : Agreement) (f : Frame) (w : Wait)
    (created ttl : Option Nat) :
    (borrow m a f w created ttl).report =
      assessWithAge m a f (wallReading w) (fun _ => eventOK m w) created ttl := rfl

/-- Whenever `assessWithAge` does not yield `.ok`, `borrow` issues no loan. -/
theorem borrow_loan_none_of_error (m : Mode) (a : Agreement) (f : Frame) (w : Wait)
    (created ttl : Option Nat)
    (hErr : (assessWithAge m a f (wallReading w)
      (fun _ => eventOK m w) created ttl).outcome.toOption = none) :
    (borrow m a f w created ttl).loan = none := by
  simp only [borrow]
  split
  · rename_i _ _ _ accepted _
    rw [accepted] at hErr
    contradiction
  · rfl

/-- A single debit selects precisely the named plain route, with no protected debit. -/
theorem plain_writer_debit (a : Agreement) (f : Frame) (now : Option Nat) (op : Unit → Bool)
    (timelyOp : op () = true) (fail : precopy .plain a f = .error .writer) :
    assess .plain a f now op =
      {reject .writer with plainWriter := some ⟨a.route, .deferred⟩} := by
  simp [assess, timelyOp, inspectArrival, fail, Rpc.returnOwner]

/-- Writer metadata may be absent or fail any combination of identity, ABI and generation.
The assessment and the borrow carry the same single increment and grant no loan or image. -/
theorem borrow_writer_debit_once (a : Agreement) (f : Frame) (w : Wait)
    (created ttl : Option Nat) (counts : String → Nat)
    (live : eventOK .plain w = true) (valid : setup a 0 = none)
    (id : f.packet.present = true ∧ f.packet.encoding = a.encoding)
    (store : storageOK a f = true) (access : permitted a.path a f = true)
    (len : f.packet.bytes.length = extent a 0) (bad : f.writer.any (matchesWriter a) = false) :
    let r := borrow .plain a f w created ttl
    r.report.outcome = .error .writer ∧ r.report.charge = none ∧ r.image = none ∧
    r.copies = [] ∧ r.loan = none ∧
    ∃ d, r.report.plainWriter = some d ∧ d.owner = .deferred ∧
      d.post counts a.route = counts a.route + 1 ∧
      ∀ other, other ≠ a.route → d.post counts other = counts other := by
  have fail := precopy_value_writer_refused .plain a f valid (fun _ => id) store access
    (by simp [admittedExtent, header, len]) bad
  have refused := no_copy_on_precheck_failure .plain a f w created ttl _ fail
  have rep : (borrow .plain a f w created ttl).report =
      {reject .writer with plainWriter := some ⟨a.route, .deferred⟩} :=
    plain_writer_debit a f (wallReading w) (fun _ => eventOK .plain w) live fail
  refine ⟨?_, ?_, refused.1, refused.2.2.1, refused.2.2.2, ⟨a.route, .deferred⟩, ?_,
    rfl, ?_, ?_⟩
  all_goals simp [rep, reject, WriterDebit.post]

/-- A caller-supplied later limit cannot make a late native reply readable. -/
theorem late_no_view (c : Rpc.Client) (t : Rpc.Tenure) (a : Agreement) (f : Frame)
    (w : Wait) (n : Nat) (observed : wallReading w = some n) (late : c.deadline < n)
    (created ttl : Option Nat := none) :
    (borrow (.reply c t) a f w created ttl).loan = none := by
  apply borrow_loan_none_of_error
  have h := late_no_result_with_age c t a f n (fun _ => eventOK (.reply c t) w) created ttl late
  simpa [assessWithAge, observed] using h

/-- When a correlated native reply from a declared member is observed
within the call deadline (`n ≤ c.deadline`) but is older than its matched positive TTL
(`t0 + d < n`), `borrow` issues no loan, reports `.error .responseAge`, and keeps the call
pending with its claim released. -/
theorem aged_reply_no_view_call_pending (c : Rpc.Client) (t : Rpc.Tenure) (a : Agreement)
    (f : Frame) (w : Wait) (n t0 d : Nat) (token : Rpc.Claim c)
    (hCorr : Rpc.correlate c t = some token)
    (hMem : member c.plan f.packet.sender = true)
    (hWall : wallReading w = some n)
    (hWithin : n ≤ c.deadline)
    (hPos : 0 < d)
    (hAged : t0 + d < n) :
    let acq := borrow (.reply c t) a f w (some t0) (some d)
    acq.loan = none ∧
    acq.report.outcome = .error .responseAge ∧
    acq.report.client = some {call := Rpc.refuse token .responseAge} ∧
    acq.report.client.map (·.call.openCall) = some true := by
  have hVerdict : Rpc.timeVerdict c.deadline
      ⟨some n, some t0, some d, eventOK (.reply c t) w⟩ = .responseAged := by
    simp [Rpc.timeVerdict, isWithinDeadline, hWithin, hPos, hAged]
  have hRep : assessWithAge (.reply c t) a f (wallReading w)
      (fun _ => eventOK (.reply c t) w) (some t0) (some d) =
      { (reject .responseAge) with
        gates := [.membership, .time],
        charge := some (Rpc.debit c.plan.key .responseAge),
        client := some {call := Rpc.refuse token .responseAge},
        completion := none } := by
    simp [assessWithAge, hWall, timedReply, hCorr, hVerdict, screened_expired,
      hMem, reject, lateRefusal, callCause, Rpc.Failure.chargesFrame,
      Rpc.stepDueFirst, Rpc.step, Rpc.refuse, Rpc.claimed, token.pending, Except.toOption,
      Nat.not_lt.mpr hWithin]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply borrow_loan_none_of_error
    simp [hRep, reject, Except.toOption]
  · rw [borrow_report, hRep]; rfl
  · rw [borrow_report, hRep]
  · rw [borrow_report, hRep]
    simp [Rpc.refuse, Rpc.claimed, token.pending]

/-- An aged reply never produces a readable loan, whether or not
correlation or membership succeeded. -/
theorem aged_reply_no_view (c : Rpc.Client) (t : Rpc.Tenure) (a : Agreement)
    (f : Frame) (w : Wait) (n t0 d : Nat)
    (hWall : wallReading w = some n)
    (hWithin : n ≤ c.deadline)
    (hPos : 0 < d)
    (hAged : t0 + d < n) :
    (borrow (.reply c t) a f w (some t0) (some d)).loan = none := by
  apply borrow_loan_none_of_error
  dsimp only [assessWithAge]
  rw [hWall]
  unfold timedReply
  cases hCorr : Rpc.correlate c t with
  | none => simp [reject, Except.toOption]
  | some token =>
    have hVerdict : Rpc.timeVerdict c.deadline
        ⟨some n, some t0, some d, eventOK (.reply c t) w⟩ = .responseAged := by
      simp [Rpc.timeVerdict, isWithinDeadline, hWithin, hPos, hAged]
    cases hMem : member c.plan f.packet.sender <;>
      simp [hVerdict, screened_missing, screened_expired, hMem, reject, Except.toOption]

/-- No successful read can outlive release, even during deferred cleanup. -/
theorem released_unreadable (v : View m a f) (l : Lease) (now : Bool)
    (name : List String) (i : Nat) : readField v (release l now) name i = none := by
  cases h : l.owner <;> cases now <;> simp [readField,release,Rpc.returnOwner,h,guard] <;> rfl

/-- After immediate return of a live lease, further releases change nothing. -/
theorem return_once (l : Lease) (live : l.owner = .held) (again : Bool) :
    (release l true).owner = .returned ∧ release (release l true) again = release l true := by
  simp [release,Rpc.returnOwner,live]

/-- Deferred release immediately revokes reads. Completion returns the frame once, and
neither another deferral nor another completion can transfer it again. -/
theorem deferred_return_once (v : View m a f) (l : Lease) (live : l.owner = .held)
    (name : List String) (i : Nat) (again : Bool) :
    let d := release l false
    d.owner = .deferred ∧ readField v d name i = none ∧ release d false = d ∧
    (release d true).owner = .returned ∧ release (release d true) again = release d true := by
  refine ⟨?_, released_unreadable v l false name i, ?_, ?_, ?_⟩
  all_goals simp [release, live, Rpc.returnOwner]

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

/-- Layout attribution is disjoint and covers exactly the selected extent. A header-only
write has neither fields nor padding, including when H and E are equal. -/
theorem partition_coverage (a : Agreement) (h : Nat) (br : Branch) (part : Partition)
    (ok : layoutPartition a h br = some part) :
    part.branch = br ∧ part.wire = List.range h ∧
    (part.wire ++ part.fields ++ part.padding).Nodup ∧
    (part.wire ++ part.fields ++ part.padding).mergeSort = List.range (writeExtent a h br) ∧
    (br = .headerOnly → h = 48 ∧ part.fields = [] ∧ part.padding = []) := by
  cases br with
  | headerOnly =>
    simp [layoutPartition] at ok
    obtain ⟨rfl, rfl⟩ := ok
    refine ⟨rfl, rfl, by simp [List.nodup_range], ?_, by simp⟩
    simp only [List.append_nil, writeExtent]
    exact List.mergeSort_of_pairwise (by simpa using (List.pairwise_le_range (n := 48)))
  | value =>
    have spec := layout_partition_spec a h part ok
    refine ⟨?_, spec.1, layout_partition_disjoint a h part ok, spec.2.2, by simp⟩
    simp only [layoutPartition, bind, Option.bind_eq_some_iff, Option.pure_def] at ok
    obtain ⟨_, _, _, _, eq⟩ := ok
    cases eq
    rfl

/-- A grant reserves E. Only the selected extent is initialized and passed to the binding. -/
theorem write_once_eq_some (tx out : Tx) (a : Agreement) (h : Nat) (bs : Bytes) :
    writeOnce tx a h bs = some out ↔
      ∃ path part, tx = .granted path (extent a h) ∧ setup a h = none ∧
        forwardingOK a h path = true ∧ layoutPartition a h (writeBranch h bs) = some part ∧
        bs.length = writeExtent a h (writeBranch h bs) ∧ bs.length ≤ extent a h ∧
        (writeBranch h bs = .headerOnly → methodOK .response bs = true ∧ field bs 4 4 = 48) ∧
        out = .initialized path bs part := by
  cases tx with
  | granted path n =>
    constructor
    · intro ok
      simp only [writeOnce, bind, Option.bind_eq_some_iff, guard, pure, failure] at ok
      obtain ⟨_, hs, _, hf, part, hp, _, hz, _, row, result⟩ := ok
      split at hs <;> try contradiction
      split at hf <;> try contradiction
      split at hz <;> try contradiction
      split at row <;> try contradiction
      cases result
      exact ⟨path, part, by grind⟩
    · rintro ⟨p, part, eq, hs, hf, hp, len, le, row, rfl⟩
      cases eq
      simp [writeOnce, guard, hs, hf, hp, len, len ▸ le]
      rw [ite_eq_left row]
      rfl
  | _ => simp [writeOnce]

/-- Sendable storage retains the correct branch and partitions precisely the written bytes. -/
theorem write_complete (tx out : Tx) (a : Agreement) (h : Nat) (bs : Bytes)
    (ok : writeOnce tx a h bs = some out) :
    ∃ path part, out = .initialized path bs part ∧ setup a h = none ∧
      layoutPartition a h (writeBranch h bs) = some part ∧
      bs.length = writeExtent a h (writeBranch h bs) ∧ bs.length ≤ extent a h := by
  obtain ⟨path, part, _, hs, _, hp, hl, le, _, ho⟩ := (write_once_eq_some tx out a h bs).mp ok
  exact ⟨path, part, ho, hs, hp, hl, le⟩

/-- The raw write path enforces forwarding eligibility, including the agreed
`A`-alignment of a protected forwarding landing address. -/
theorem write_forwarding_refused (a : Agreement) (h : Nat) (path : Transport) (n : Nat)
    (bs : Bytes) (bad : forwardingOK a h path = false) :
    writeOnce (.granted path n) a h bs = none := by
  cases hw : writeOnce (.granted path n) a h bs with
  | none => rfl
  | some out =>
    obtain ⟨_, _, ht, _, hf, _⟩ := (write_once_eq_some _ out a h bs).mp hw
    cases ht
    simp_all

/-- An agreement that fails `setup` can never initialize a grant. -/
theorem rejected_setup_no_write (tx : Tx) (a : Agreement) (h : Nat) (bs : Bytes)
    (issue : SetupIssue) (hBad : setup a h = some issue) :
    writeOnce tx a h bs = none := by
  cases tx <;> simp [writeOnce, hBad, guard, failure]

/-- An agreement that fails `setup` is rejected by `prepareRoute`. -/
theorem rejected_setup_no_prepare (a : Agreement) (h : Nat) (transport : Transport)
    (issue : SetupIssue) (hBad : setup a h = some issue) :
    prepareRoute a h transport = .error issue := by
  unfold prepareRoute
  split <;> simp_all

/-- No `PreparedRoute` can exist for an agreement that fails `setup`. -/
theorem rejected_setup_no_prepared_route (a : Agreement) (h : Nat) (issue : SetupIssue)
    (hBad : setup a h = some issue) :
    ¬ ∃ pr : PreparedRoute, pr.agreement = a ∧ pr.headerLen = h := by
  rintro ⟨pr, hA, hH⟩
  have hOk := pr.setupOK
  rw [hA, hH, hBad] at hOk
  cases hOk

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

/-- A returned typed word uses exactly the selected leaf, the current live generation, and
the validated backing layout/header identity (without comparing padding bytes). -/
theorem field_interpretation (v : View m a f) (l : Lease) (name : List String) (i : Nat)
    (out : Word) (ok : readField v l name i = some out) :
    l.owner = .held ∧ l.identity = key f a.path ∧ l.layout = a.expected ∧
    l.headerLen = header m ∧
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
        exact ⟨checks.1,checks.2.1,checks.2.2.2.1,checks.2.2.2.2,fields,leaf,fs,
          List.mem_of_find?_eq_some found,of_decide_eq_true matchPath,rfl,‹_›,‹_›,rfl⟩
      · contradiction
    · contradiction
  · contradiction

private theorem subslice_eq_of_slice_eq {α : Type} {xs ys : List α} {p s k n : Nat}
    (hSlice : (xs.drop p).take s = (ys.drop p).take s) (hBound : k + n ≤ s) :
    (xs.drop (p + k)).take n = (ys.drop (p + k)).take n := by
  have h1 : (((xs.drop p).take s).drop k).take n = (((ys.drop p).take s).drop k).take n :=
    congrArg (fun l => (l.drop k).take n) hSlice
  rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)] at h1
  rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)] at h1
  exact h1

/-- `readField` is observationally invariant under padding-only
differences (`req~wire-native-padding-meaningless~1`,
`req~wire-native-padding-view-independent~1`,
`req~wire-native-padding-comparison-independent~1`,
`req~wire-native-padding-equality-independent~1`). -/
theorem read_field_padding_invariant {f₁ f₂ : Frame}
    (v₁ : View m a f₁) (v₂ : View m a f₂) (l₁ l₂ : Lease)
    (name : List String) (i : Nat)
    (hKey : key f₁ a.path = key f₂ a.path)
    (hOwner : l₁.owner = l₂.owner)
    (hId : l₁.identity = l₂.identity)
    (hPath : l₁.path = l₂.path)
    (hLayout : l₁.layout = l₂.layout)
    (hHdr : l₁.headerLen = l₂.headerLen)
    (hFields : SameFields m a l₁.bytes l₂.bytes) :
    readField v₁ l₁ name i = readField v₂ l₂ name i := by
  unfold readField
  rw [hKey, hOwner, hId, hPath, hLayout, hHdr]
  by_cases hLive : l₂.owner = .held ∧ l₂.identity = key f₂ a.path ∧ l₂.path = a.path ∧
      l₂.layout = a.expected ∧ l₂.headerLen = header m
  · simp only [Bind.bind, guard, hLive, pure]
    cases hFlat : flatten [] 0 a.expected.size a.expected.layout with
    | none => simp
    | some fields =>
      simp only [Option.bind_some]
      cases hFind : fields.find? (fun x => decide (x.path = name)) with
      | none => simp
      | some leaf =>
        simp only [Option.bind_some]
        by_cases hIn : (i + 1) * width leaf.kind ≤ leaf.range.size
        · simp only [hIn, ↓reduceIte, Option.bind_some, hFields.1]
          by_cases hRoom :
              offset a (header m) + leaf.range.offset + i * width leaf.kind + width leaf.kind ≤
                l₂.bytes.length
          · simp only [hRoom, ↓reduceIte, Option.bind_some]
            have hMem := List.mem_of_find?_eq_some hFind
            have hSpan := hFields.2 fields leaf hFlat hMem
            have hSub := subslice_eq_of_slice_eq (k := i * width leaf.kind)
              (n := width leaf.kind) hSpan (by rw [Nat.add_mul, Nat.one_mul] at hIn; exact hIn)
            rw [hSub]
          · simp [hRoom, failure]
        · simp [hIn, failure]
  · simp [hLive, guard, failure]

/-- `readInStore` is observationally invariant under padding-only
differences across well-formed `(View, LeaseStore)` pairs. -/
theorem read_in_store_padding_invariant {f₁ f₂ : Frame}
    (store₁ store₂ : LeaseStore) (v₁ : View m a f₁) (v₂ : View m a f₂) (k : Key)
    (name : List String) (i : Nat)
    (hKey : key f₁ a.path = key f₂ a.path)
    (hBound₁ : StoreBound m a store₁ f₁ k)
    (hBound₂ : StoreBound m a store₂ f₂ k)
    (hSameFrame : SameFields m a f₁.packet.bytes f₂.packet.bytes)
    (hOwner : (store₁ k).map Lease.owner = (store₂ k).map Lease.owner) :
    readInStore store₁ v₁ k name i = readInStore store₂ v₂ k name i := by
  unfold readInStore
  cases hs₁ : store₁ k with
  | none =>
    cases hs₂ : store₂ k with
    | none => rfl
    | some _ => simp [hs₁, hs₂] at hOwner
  | some l₁ =>
    cases hs₂ : store₂ k with
    | none => simp [hs₁, hs₂] at hOwner
    | some l₂ =>
      simp only [hs₁, hs₂, Option.map_some, Option.some.injEq] at hOwner
      obtain ⟨hId₁, hPath₁, hLay₁, hHdr₁, hF₁⟩ := hBound₁ l₁ hs₁
      obtain ⟨hId₂, hPath₂, hLay₂, hHdr₂, hF₂⟩ := hBound₂ l₂ hs₂
      have hSameLease : SameFields m a l₁.bytes l₂.bytes := by
        refine ⟨hF₁.1.trans (hSameFrame.1.trans hF₂.1.symm), ?_⟩
        intro fields leaf hFlat hMem
        exact (hF₁.2 fields leaf hFlat hMem).trans
          ((hSameFrame.2 fields leaf hFlat hMem).trans (hF₂.2 fields leaf hFlat hMem).symm)
      simp only [Option.bind_eq_bind, Option.bind_some]
      exact read_field_padding_invariant v₁ v₂ l₁ l₂ name i hKey hOwner
        (hId₁.trans (hKey.trans hId₂.symm))
        (hPath₁.trans hPath₂.symm)
        (hLay₁.trans hLay₂.symm)
        (hHdr₁.trans hHdr₂.symm)
        hSameLease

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

/-- Every reachable initialization covers exactly the written bytes in an E-sized grant. -/
theorem reachable_initialized_from_write (p : Transport) (bs : Bytes) (part : Partition)
    (hr : TxReachable (.initialized p bs part)) :
    ∃ a h, setup a h = none ∧ layoutPartition a h (writeBranch h bs) = some part ∧
      part.branch = writeBranch h bs ∧ bs.length = writeExtent a h part.branch ∧
      bs.length ≤ extent a h ∧ part.wire = List.range h ∧
      (part.wire ++ part.fields ++ part.padding).Nodup ∧
      (part.wire ++ part.fields ++ part.padding).mergeSort = List.range bs.length := by
  cases hr with
  | @step tx0 _ _ hstep =>
    cases hstep with
    | @init _ _ a h _ ok =>
      obtain ⟨_, _, hout, hSetup, hp, size, le⟩ := write_complete _ _ a h _ ok
      cases hout
      obtain ⟨br, wire, disjoint, cover, _⟩ := partition_coverage a h _ part hp
      exact ⟨a, h, hSetup, hp, br, by rw [br, size], le, wire, disjoint, size.symm ▸ cover⟩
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

/-- Every `PreparedTxReachable` state is also `TxReachable`. -/
theorem prepared_tx_reachable_implies_tx_reachable (pr : PreparedRoute) (tx : Tx)
    (hr : PreparedTxReachable pr tx) : TxReachable tx := by
  induction hr with
  | start => exact .start
  | step _ st ih =>
    cases st with
    | grant => exact .step ih (.grant pr.transport (extent pr.agreement pr.headerLen))
    | init _ ok => exact .step ih (.init ok)
    | send ok => exact .step ih (.send ok)
    | cancel ok => exact .step ih (.cancel ok)

/-- In any prepared-route transmit history, `.granted` carries the
route's fixed transport and `extent pr.agreement pr.headerLen`. -/
theorem prepared_reachable_granted_fixed (pr : PreparedRoute) (p : Transport) (n : Nat)
    (hr : PreparedTxReachable pr (.granted p n)) :
    p = pr.transport ∧ n = extent pr.agreement pr.headerLen := by
  cases hr with
  | step _ st =>
    cases st with
    | grant => exact ⟨rfl, rfl⟩
    | init _ ok =>
      obtain ⟨_, _, hout, _⟩ := write_complete _ _ _ _ _ ok
      cases hout
    | send ok =>
      have ⟨⟨_, _, hEq⟩, _⟩ := send_consumes _ _ ok
      cases hEq
    | cancel ok =>
      cases ‹Tx› <;> simp [abandon] at ok

/-- Prepared writes carry the matching producer row, maximum bound and exact partition. -/
theorem prepared_reachable_initialized_provenance (pr : PreparedRoute) (p : Transport)
    (bs : Bytes) (part : Partition)
    (hr : PreparedTxReachable pr (.initialized p bs part)) :
    p = pr.transport ∧ part.branch = writeBranch pr.headerLen bs ∧
    setup pr.agreement pr.headerLen = none ∧
    bs.length = writeExtent pr.agreement pr.headerLen part.branch ∧
    bs.length ≤ extent pr.agreement pr.headerLen ∧ ProducerWitness pr bs part.branch ∧
    (part.branch = .value → part = pr.partition) ∧
    (part.branch = .headerOnly → part = ⟨.headerOnly, List.range 48, [], []⟩) := by
  cases hr with
  | @step tx0 _ hPrev st =>
    cases st with
    | @init _ _ bs' witness ok =>
      obtain ⟨p', part', ht, hs, _, hp, len, le, _, ho⟩ := (write_once_eq_some ..).mp ok
      cases ho
      rw [ht] at hPrev
      have fixed := (prepared_reachable_granted_fixed _ _ _ hPrev).1
      have br := (partition_coverage _ _ _ _ hp).1
      refine ⟨fixed, br, hs, by rw [br]; exact len, le, br.symm ▸ witness, ?_, ?_⟩
      · intro value
        rw [← br, value] at hp
        exact Option.some.inj (hp.symm.trans pr.partOK)
      · intro hdr
        rw [← br, hdr] at hp
        simp [layoutPartition] at hp
        rw [← hp.2, hp.1]
    | send ok =>
      have ⟨⟨_, _, hEq⟩, _⟩ := send_consumes _ _ ok
      cases hEq
    | cancel ok =>
      cases ‹Tx› <;> simp [abandon] at ok

/-- Every sent state in a prepared-route transmit history consumes at
most one copy from a setup-validated route and a producer-witnessed payload of exact extent. -/
theorem prepared_reachable_sent_from_producer (pr : PreparedRoute) (k : Nat)
    (hr : PreparedTxReachable pr (.sent k)) :
    k ≤ 1 ∧ setup pr.agreement pr.headerLen = none ∧
    ∃ bs br, ProducerWitness pr bs br ∧ br = writeBranch pr.headerLen bs ∧
      bs.length = writeExtent pr.agreement pr.headerLen br ∧
      bs.length ≤ extent pr.agreement pr.headerLen := by
  cases hr with
  | @step tx0 _ hPrev st =>
    cases st with
    | init _ ok =>
      obtain ⟨_, _, hout, _⟩ := write_complete _ _ _ _ _ ok
      cases hout
    | send ok =>
      cases tx0 with
      | initialized p bs part =>
        have hCopies : k ≤ 1 := by
          obtain ⟨⟨n, hLe, hEq⟩, _⟩ := send_consumes _ _ ok
          cases hEq; exact hLe
        obtain ⟨_, br, hSetup, hLen, le, hWit, _⟩ :=
          prepared_reachable_initialized_provenance pr p bs part hPrev
        exact ⟨hCopies, hSetup, bs, _, hWit, br, hLen, le⟩
      | _ => simp [transmit] at ok
    | cancel ok =>
      cases ‹Tx› <;> simp [abandon] at ok

private theorem checked_header_branch (r : Reply) (front tail : Bytes)
    (ok : replyHeader r 48 = .ok front) (ne : r.result ≠ 0) :
    writeBranch 48 (front ++ tail) = .headerOnly ∧
    methodOK .response (front ++ tail) = true ∧ field (front ++ tail) 4 4 = 48 := by
  unfold replyHeader at ok
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals try contradiction
  cases ok
  rename_i _ checked
  have row : responseTuple r.result r.status.toNat r.refusal = true :=
    (check_response_fields_iff ..).mp (by rw [← Reply.checkFields, checked]; rfl)
  have limits : r.result < 256 ∧ r.refusal < 256 := by
    unfold responseTuple at row
    split at row <;> simp at row <;> omega
  have status : r.status.toNat < 256^2 := by cases r.status <;> decide
  simp (disch := simp) [writeBranch, methodOK, field, List.drop_append, List.drop_eq_nil_of_le]
  rw [read_write_be _ _ status, read_write_be _ _ (by decide)]
  simp [readBE, readLE, BitVec.toNat_ofNat, Nat.mod_eq_of_lt limits.1,
    Nat.mod_eq_of_lt limits.2, row, ne]

/-- Every bodyless emission has exactly the common header and a non-Value response row. -/
theorem emit_reply_header (a : Agreement) (r : Reply) (bs : Bytes)
    (ok : emitReply a r none = .ok bs) :
    bs.length = 48 ∧ writeBranch 48 bs = .headerOnly ∧
      methodOK .response bs = true ∧ field bs 4 4 = 48 := by
  unfold emitReply at ok
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals try contradiction
  all_goals try cases ok
  rename_i ne _ front hf _
  simp only [List.append_nil]
  exact ⟨by simp [reply_header_length _ _ _ hf], checked_header_branch r front _ hf ne⟩

/-- Rounding up for a valid agreement never places the inner value inside the header. -/
theorem header_before_value (a : Agreement) (h : Nat) (ok : setup a h = none) : h ≤ offset a h := by
  have pos := Nat.pos_of_ne_zero (setup_boundaries _ _ ok).2.1
  let n := h + a.expected.alignment - 1
  have bound := Nat.mod_lt n pos
  have total := Nat.div_add_mod n a.expected.alignment
  unfold offset
  rw [Nat.mul_comm]
  dsimp [n] at bound total
  omega

/-- A successful setup reserves at least the entire header, even with no readable fields. -/
theorem header_fits (a : Agreement) (h : Nat) (ok : setup a h = none) : h ≤ extent a h :=
  Nat.le_trans (header_before_value a h ok) (Nat.le_add_right _ _)

/-- Every setup-approved transport can send initialized storage on its fixed path. -/
theorem prepared_can_send (pr : PreparedRoute) (bs : Bytes) (part : Partition) :
    ∃ k, transmit (.initialized pr.transport bs part) = some (.sent k) := by
  have valid := pr.forwardOK
  cases path : pr.transport with
  | zeroCopy => exact ⟨0, rfl⟩
  | owned => exact ⟨1, rfl⟩
  | forwarding addr align safe =>
    simp only [path, forwardingOK, Bool.and_eq_true, decide_eq_true_eq] at valid
    exact ⟨1, by simp [transmit, valid.1.1, valid.1.2]⟩

private theorem response_value_branch (r : Reply) (n : Nat) (front tail : Bytes)
    (ok : replyHeader r n = .ok front) (zero : r.result = 0) :
    writeBranch 48 (front ++ tail) = .value := by
  unfold replyHeader at ok
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals try contradiction
  cases ok
  simp (disch := simp) [writeBranch, field, List.drop_append, List.drop_eq_nil_of_le,
    readBE, readLE, zero]

/-- A present body always selects Value, even when it has size zero and E = H. -/
theorem emit_reply_value (a : Agreement) (r : Reply) (body bs : Bytes)
    (setupOK : setup a 48 = none) (ok : emitReply a r (some body) = .ok bs) :
    bs.length = extent a 48 ∧ writeBranch 48 bs = .value := by
  have rounded := header_before_value _ _ setupOK
  unfold emitReply at ok
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals try contradiction
  all_goals try cases ok
  rename_i valid _ front hf _
  simp at valid
  constructor
  · have hem : (emitNative a.expected (some body)).length = a.expected.size := by
      unfold emitNative
      split <;> try simp
      split <;> try simp
      split <;> simp
    simp [reply_header_length _ _ _ hf, extent, hem]
    omega
  · rw [List.append_assoc]
    exact response_value_branch _ _ _ _ hf valid.1

/-- Full Value replies use the prepared Value partition and the entire grant. -/
theorem value_reply_reachable (pr : PreparedRoute) (h : pr.headerLen = 48) (r : Reply)
    (body bs : Bytes) (em : emitReply pr.agreement r (some body) = .ok bs) :
    let ready := Tx.initialized pr.transport bs pr.partition
    bs.length = extent pr.agreement pr.headerLen ∧ PreparedTxReachable pr ready ∧
      ∃ k, transmit ready = some (.sent k) ∧ PreparedTxReachable pr (.sent k) := by
  have ok := pr.setupOK
  rw [h] at ok
  obtain ⟨len, br⟩ := emit_reply_value _ _ _ _ ok em
  rw [← h] at len br
  have written : writeOnce (.granted pr.transport (extent pr.agreement pr.headerLen))
      pr.agreement pr.headerLen bs = some (.initialized pr.transport bs pr.partition) := by
    apply (write_once_eq_some ..).mpr
    refine ⟨_, _, rfl, pr.setupOK, pr.forwardOK, ?_, ?_, Nat.le_of_eq len, ?_, rfl⟩
    · rw [br]; exact pr.partOK
    · rw [br]; exact len
    · simp [br]
  have wit : ProducerWitness pr bs (writeBranch pr.headerLen bs) := by
    rw [br]
    exact .reply r (some body) bs h em
  have init : PreparedTxReachable pr (.initialized pr.transport bs pr.partition) :=
    .step (.step .start .grant) (.init wit written)
  obtain ⟨k, sent⟩ := prepared_can_send pr bs pr.partition
  exact ⟨len, init, k, sent, .step init (.send sent)⟩

/-- A checked bodyless emission reaches initialization and send on every prepared RPC
transport. There is no premise about strict inequality between the maximum E and H. -/
theorem header_reply_reachable (pr : PreparedRoute) (h : pr.headerLen = 48) (r : Reply)
    (bs : Bytes) (em : emitReply pr.agreement r none = .ok bs) :
    let ready := Tx.initialized pr.transport bs ⟨.headerOnly, List.range 48, [], []⟩
    bs.length = 48 ∧ PreparedTxReachable pr ready ∧
      ∃ k, transmit ready = some (.sent k) ∧ PreparedTxReachable pr (.sent k) := by
  obtain ⟨len, br, row⟩ := emit_reply_header _ _ _ em
  have choice : writeBranch pr.headerLen bs = .headerOnly := h.symm ▸ br
  let part := Partition.mk .headerOnly (List.range 48) [] []
  have written : writeOnce (.granted pr.transport (extent pr.agreement pr.headerLen))
      pr.agreement pr.headerLen bs = some (.initialized pr.transport bs part) := by
    apply (write_once_eq_some ..).mpr
    refine ⟨_, _, rfl, pr.setupOK, pr.forwardOK, ?_, ?_, ?_, fun _ => row, rfl⟩
    · rw [choice, h]; rfl
    · rw [choice, h]; exact len
    · rw [len, ← h]; exact header_fits _ _ pr.setupOK
  have wit : ProducerWitness pr bs (writeBranch pr.headerLen bs) := by
    rw [choice]
    exact .reply r none bs h em
  have init : PreparedTxReachable pr (.initialized pr.transport bs part) :=
    .step (.step .start .grant) (.init wit written)
  obtain ⟨k, sent⟩ := prepared_can_send pr bs part
  exact ⟨len, init, k, sent, .step init (.send sent)⟩

/-- Concrete checked representatives for all three header-only rows, for any prepared RPC
route, including a zero-size Value and a larger Value on an over-aligned layout. -/
theorem prepared_header_rows (pr : PreparedRoute) (h : pr.headerLen = 48) (result kind : Nat)
    (row : (result = 1 ∧ kind = 0) ∨ (result = 2 ∧ kind = 4) ∨ (result = 3 ∧ kind = 5)) :
    ∃ bs k, emitReply pr.agreement ⟨1,1,⟨0,1⟩,result,.aborted,kind⟩ none = .ok bs ∧
      bs.length = 48 ∧
      PreparedTxReachable pr (.initialized pr.transport bs ⟨.headerOnly, List.range 48, [], []⟩) ∧
      PreparedTxReachable pr (.sent k) := by
  have ok := pr.setupOK
  rw [h] at ok
  let r : Reply := ⟨1,1,⟨0,1⟩,result,.aborted,kind⟩
  have em : ∃ bs, emitReply pr.agreement r none = .ok bs := by
    rcases row with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      simp only [emitReply, ok] <;> exact ⟨_, rfl⟩
  obtain ⟨bs, em⟩ := em
  obtain ⟨len, init, k, _, sent⟩ := header_reply_reachable _ h _ _ em
  exact ⟨bs, k, em, len, init, sent⟩

/-- A prepared route always has a producer family, without a sent-state premise. -/
theorem prepared_supported (pr : PreparedRoute) :
    pr.headerLen = 0 ∨ pr.headerLen = 32 ∨ pr.headerLen = 48 :=
  (setup_boundaries _ _ pr.setupOK).1

/-- Unsupported lengths have the same named failure throughout preparation. -/
theorem unsupported_no_write (a : Agreement) (h : Nat) (p : Transport) (tx : Tx) (bs : Bytes)
    (bad : supportedHeader h = false) :
    setup a h = some ⟨a.route, a.expected.typeID, .header⟩ ∧
    prepareRoute a h p = .error ⟨a.route, a.expected.typeID, .header⟩ ∧
    writeOnce tx a h bs = none := by
  have no := setup_header_refused a h bad
  exact ⟨no, rejected_setup_no_prepare _ _ _ _ no, rejected_setup_no_write _ _ _ _ _ no⟩

/-- `reachable_forwarding_aligned` (
`req~wire-native-carrier-crossing-alignment-preserved~1`):
every send of a prepared protected forwarding route consumes at most one copy and lands at a
non-null address aligned to both the transport alignment and the agreed native alignment `A`. -/
theorem reachable_forwarding_aligned (pr : PreparedRoute) (k addr align : Nat) (rf : Bool)
    (hT : pr.transport = .forwarding addr align rf) (hProt : pr.headerLen ≠ 0)
    (hr : PreparedTxReachable pr (.sent k)) :
    k ≤ 1 ∧ rf = true ∧ 0 < addr ∧ 0 < align ∧ addr % align = 0 ∧
      addr % pr.agreement.expected.alignment = 0 := by
  have hk := (prepared_reachable_sent_from_producer pr k hr).1
  have hf := pr.forwardOK
  rw [hT] at hf
  simp only [forwardingOK, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq,
    hProt, false_or] at hf
  exact ⟨hk, hf.1.1, hf.1.2.1, hf.1.2.2.1, hf.1.2.2.2, hf.2⟩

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

/-! ## Executable verification checks (`req~wire-native-deadline-acceptance-events~4`,
age, padding and route preparation) -/

-- Stage 5 `req~wire-native-deadline-acceptance-events~4`: distinct nested waits vs enclosing op.
private def liveEnclosing : Wait := .bounded ⟨50, some 10⟩ (some ⟨200, some 100⟩)
private def expiredEnclosing : Wait := .bounded ⟨50, some 60⟩ (some ⟨200, some 100⟩)
-- A timely shutdown notice leaves a bounded wait pending (equality
-- included); cancel, terminal failure, peer loss and expiry still end it; idle observes it.
#guard advance liveEnclosing .shutdown == .pending
#guard advance (.bounded ⟨10, some 10⟩ none) .shutdown == .pending
#guard advance expiredEnclosing .shutdown == .expired
#guard advance (.bounded ⟨10, none⟩ none) .shutdown == .expired
#guard advance .idle .shutdown == .cancelled
#guard settle (settle .pending liveEnclosing .shutdown) liveEnclosing .cancel == .cancelled
#guard settle (settle .pending liveEnclosing .shutdown) liveEnclosing .sendFailure == .failed
#guard settle (settle .pending liveEnclosing .shutdown) liveEnclosing .peerLoss == .reportedLoss
#guard settle (settle .pending liveEnclosing .shutdown) liveEnclosing .accepted == .success
#guard settle (settle .pending liveEnclosing .shutdown) expiredEnclosing .wake == .expired
#guard settleNested .pending liveEnclosing .expired == .failed
#guard settleNested .pending liveEnclosing .cancelled == .cancelled
#guard settleNested .pending liveEnclosing .success == .pending
#guard settleNested .pending expiredEnclosing .expired == .expired
#guard settleNested .cancelled liveEnclosing .success == .cancelled
#guard settleNested .expired liveEnclosing .expired == .expired

-- Padding-only differences never cause `readField` to fail.
private def padLayout : Layout := .field "val" 0 2 2 (.scalar .u16 1 2)
private def padIdent : Identity := ⟨"PadU16", 4, 2, padLayout, "le64", true⟩
private def padAgr : Agreement :=
  ⟨"r", padIdent, padIdent, 0xf0e2, none, 1, ⟨some 0xf0e2, []⟩,
    .direct ⟨some 2, 2, true, 2⟩, none, none⟩
private def padSrc : RawSource := ⟨"pub.example", 1, 1, 1, 0x8001⟩
private def padFrame (p0 p1 : Octet) : Frame :=
  ⟨⟨[11, 0, p0, p1], padSrc, none, 0xf0e2, true⟩, 64, 4,
    some ⟨padIdent, 1, none⟩, 7, 4, true, .owned⟩
private def padLoanA := (borrow .plain padAgr (padFrame 0x00 0x00) .idle).loan
private def padLoanB := (borrow .plain padAgr (padFrame 0xAA 0x55) .idle).loan
#guard padLoanA.isSome && padLoanB.isSome
#guard (padLoanA.bind fun (vA, _) => padLoanB.bind fun (_, lB) =>
  readField vA lB ["val"] 0) == some ⟨.u16, 11⟩
#guard (padLoanB.bind fun (vB, _) => padLoanA.bind fun (_, lA) =>
  readField vB lA ["val"] 0) == some ⟨.u16, 11⟩

-- `borrow` threads response age (`created=10, ttl=9` at `wall=20, D=20`).
private def ageKey : RouteKey := ⟨.response, 1, none, .explicitNone⟩
private def ageSrc : RawSource := ⟨"srv.example", 1, 1, 1, 1⟩
private def agePlan : Plan := ⟨ageKey, [⟨"srv", ageSrc, ageKey, .unconfigured⟩], .unconfigured⟩
private def ageClient : Rpc.Client :=
  { tenure := ⟨1, 42, 0⟩, plan := agePlan, clientID := 1, sent := ⟨0, 1⟩, deadline := 20 }
private def ageFrame : Frame :=
  ⟨⟨List.replicate 52 0, ageSrc, none, 0xf0e2, true⟩, 64, 52,
    some ⟨padIdent, 1, none⟩, 1, 52, true, .owned⟩
private def agedAcq :=
  borrow (.reply ageClient ⟨1, 42, 0⟩) padAgr ageFrame
    (.bounded ⟨10, some 10⟩ (some ⟨20, some 20⟩)) (some 10) (some 9)
#guard agedAcq.loan.isNone
#guard match agedAcq.report.outcome with | .error .responseAge => true | _ => false
#guard agedAcq.report.client.map (·.call.openCall) == some true
#guard agedAcq.report.client.bind Rpc.Update.timeout == none

-- A mismatched built layout fails both `prepareRoute` and `writeOnce`.
private def badBuiltIdent : Identity := {padIdent with size := 8}
private def badSetupAgr : Agreement := {padAgr with built := badBuiltIdent}
#guard (prepareRoute badSetupAgr 0 .zeroCopy).toOption.isNone
#guard (writeOnce (.granted .zeroCopy 4) badSetupAgr 0 [11, 0, 0, 0]).isNone
#guard (prepareRoute padAgr 0 .zeroCopy).toOption.isSome
#guard (writeOnce (.granted .zeroCopy 4) padAgr 0 [11, 0, 0, 0]).bind transmit == some (.sent 0)

-- The arrival is judged before any copy; a copy-route image is
-- made only after the pre-copy admission and is never replaced by caller bytes.
private def u16Ident : Identity := ⟨"U16", 2, 2, .field "val" 0 2 2 (.scalar .u16 1 2), "le", true⟩
private def u16Agr (p : Path) : Agreement :=
  ⟨"r", u16Ident, u16Ident, 0xf0e2, none, 1, ⟨some 0xf0e2, []⟩, p, none, none⟩
private def copyA : Agreement := u16Agr (.copy 1024 64 true true)
private def directA : Agreement := u16Agr (.direct ⟨some 2, 2, true, 2⟩)
private def u16Frame (bs : Bytes) (gen : Nat := 7) (w : Option Writer := some ⟨u16Ident, 1, none⟩) :
    Frame :=
  ⟨⟨bs, padSrc, none, 0xf0e2, true⟩, 64, 64, w, gen, bs.length, true, .owned⟩
private def copyAcq := borrow .plain copyA (u16Frame [7, 0]) .idle
-- A valid copy acquisition reads 7 from its single private image, one payload copy, no staging.
#guard (copyAcq.loan.bind fun (v, l) => readField v l ["val"] 0) == some ⟨.u16, 7⟩
#guard copyAcq.copies == [2] && copyAcq.staging == [] && copyAcq.image.isSome
-- Mutating the shared source afterwards changes nothing read through the retained lease.
#guard ((borrow .plain copyA (u16Frame [99, 0]) .idle).loan.bind fun (vMut, _) =>
  copyAcq.loan.bind fun (_, l) => readField vMut l ["val"] 0) == some ⟨.u16, 7⟩
-- A short (one-byte) arrival is refused before any copy, and no caller can substitute bytes.
#guard (borrow .plain copyA (u16Frame [99]) .idle).loan.isNone
#guard (borrow .plain copyA (u16Frame [99]) .idle).copies == []
#guard (borrow .plain copyA (u16Frame [99]) .idle).image.isNone
-- A direct lease holds exactly the arrival bytes; no image, no copy.
#guard ((borrow .plain directA (u16Frame [7, 0]) .idle).loan.any fun (_, l) => l.bytes == [7, 0])
#guard (borrow .plain directA (u16Frame [7, 0]) .idle).copies == []
#guard (borrow .plain directA (u16Frame [7, 0]) .idle).image.isNone
-- A lease of another storage generation reads nothing.
#guard ((borrow .plain copyA (u16Frame [7, 0] 8) .idle).loan.bind fun (vOther, _) =>
  copyAcq.loan.bind fun (_, l) => readField vOther l ["val"] 0) == none
-- Wrong writer generation and missing writer: refused before any copy.
#guard (borrow .plain copyA (u16Frame [7, 0] 7 (some ⟨u16Ident, 2, none⟩)) .idle).loan.isNone
#guard (borrow .plain copyA (u16Frame [7, 0] 7 (some ⟨u16Ident, 2, none⟩)) .idle).copies == []
#guard match (borrow .plain copyA (u16Frame [7, 0] 7 none) .idle).report.outcome with
  | .error .writer => true
  | _ => false
#guard (borrow .plain copyA (u16Frame [7, 0] 7 none) .idle).copies == []

-- A protected `A = 2` route refuses forwarding address 1 even under transport
-- alignment 1, accepts aligned address 2, and keeps the transport-specific failures.
private def protU16 : Agreement :=
  { directA with release := some ⟨u16Ident, 0xf0e2, [⟨0, 2⟩], "e2e-native-v1"⟩ }
#guard setup protU16 48 == none
#guard (prepareRoute protU16 48 (.forwarding 1 1 true)).toOption.isNone
#guard (prepareRoute protU16 48 (.forwarding 2 1 true)).toOption.isSome
#guard (prepareRoute protU16 48 (.forwarding 2 4 true)).toOption.isNone
#guard (prepareRoute protU16 48 (.forwarding 2 2 false)).toOption.isNone
#guard (prepareRoute protU16 48 (.forwarding 2 0 true)).toOption.isNone
#guard (writeOnce (.granted (.forwarding 1 1 true) 50) protU16 48 (List.replicate 50 0)).isNone
#guard ((writeOnce (.granted (.forwarding 2 1 true) 50) protU16 48 (List.replicate 50 0)).bind
  transmit) == some (.sent 1)
-- Unprotected forwarding keeps the transport-only rule.
#guard (prepareRoute directA 0 (.forwarding 1 1 true)).toOption.isSome

-- Late and failed observations apply even when the inner operation succeeds or stays pending.
#guard [Progress.pending, .success].all fun p =>
  settleNested .pending expiredEnclosing p == .expired &&
  settleNested .pending (.bounded ⟨10,some 10⟩ (some ⟨20,none⟩)) p == .expired &&
  settleNested .success expiredEnclosing p == .success &&
  settleNested .pending (.bounded ⟨10,some 10⟩ none) p == .pending

-- SL8. Only trust varies across these direct views of the same aligned, initialized Value.
private def directRead (t : Trust) : Option Word :=
  (borrow .plain (u16Agr (.direct t)) (u16Frame [7,0]) .idle).loan.bind fun (v,l) =>
    readField v l ["val"] 0
#guard directRead ⟨some 2,2,true,2⟩ == some ⟨.u16,7⟩
#guard directRead ⟨some 3,2,true,2⟩ == some ⟨.u16,7⟩
#guard directRead ⟨some 3,2,false,1⟩ == some ⟨.u16,7⟩
#guard (directRead ⟨some 1,2,false,2⟩).isNone
#guard (directRead ⟨none,2,false,2⟩).isNone
#guard (directRead ⟨some 3,2,true,1⟩).isNone
#guard (directRead ⟨some 2,2,true,3⟩).isNone

-- Shared records must fit. The copy mechanism tolerates racing writers, a direct view cannot.
private def racingRead (a : Agreement) (size : Nat) : Option Word := do
  let records ← acquireRecords size ⟨0,8⟩ ⟨8,24⟩ true true
  let f := {u16Frame [7,0] with exclusive := false, records}
  let (v,l) ← (borrow .plain a f .idle).loan
  readField v l ["val"] 0
#guard (racingRead directA 32).isNone && racingRead copyA 32 == some ⟨.u16,7⟩
#guard (racingRead copyA 31).isNone
#guard (borrow .plain copyA {u16Frame [7,0] with base := 1024} .idle).image.isNone
#guard (borrow .plain copyA {u16Frame [7,0] with initialized := 1} .idle).image.isNone
#guard copyAcq.loan.any fun (v,l) =>
  let d := release l false
  let done := release d true
  d.owner == .deferred && (readField v d ["val"] 0).isNone && release d false == d &&
    done.owner == .returned && release done false == done && release done true == done &&
    (readField v done ["val"] 0).isNone

private def writerRefusal (w : Option Writer) : Bool :=
  let acq := borrow .plain copyA (u16Frame [7,0] 7 w) .idle
  let counts := fun (_ : String) => 6
  match acq.report.outcome, acq.report.plainWriter with
  | .error .writer, some d =>
    d.route == copyA.route && d.post counts copyA.route == 7 && d.post counts "other" == 6 &&
    d.owner == .deferred && acq.report.charge.isNone && acq.image.isNone &&
    acq.copies.isEmpty && acq.loan.isNone
  | _, _ => false
#guard writerRefusal none
#guard writerRefusal (some ⟨{u16Ident with abi := "other"},1,none⟩)
#guard writerRefusal (some ⟨{u16Ident with typeID := "other"},1,none⟩)
#guard writerRefusal (some ⟨{u16Ident with typeID := "other", abi := "other"},1,none⟩)

private def copyResponse := {protU16 with path := copyA.path}
private def emptyResponse : Agreement :=
  let i : Identity := ⟨"Empty",0,16,.empty,"le",true⟩
  { copyResponse with
    expected := i, built := i,
    release := some ⟨i,0xf0e2,[],"e2e-native-v1"⟩ }
private def replyRow (result kind : Nat) : Reply :=
  ⟨(deriveID ageKey ageSrc).getD 0,1,⟨0,1⟩,result,if result = 0 then .ok else .aborted,kind⟩
private def threeRows := [replyRow 1 0, replyRow 2 4, replyRow 3 5]
private def liveReply := Mode.reply ageClient ageClient.tenure
private def atDeadline : Wait := .bounded ⟨9,some 9⟩ (some ⟨20,some 20⟩)
private def replyFrame (a : Agreement) (r : Reply) (body : Option Bytes) : Frame :=
  let bs := (emitReply a r body).toOption.getD []
  let writer := if body.isSome then some (Writer.mk a.expected 1 none) else none
  ⟨⟨bs, ageSrc, some (Int32.ofNat r.status.toNat), a.encoding, true⟩,
    65, 64, writer, 7, bs.length, false, .owned⟩
private def headerRoundTrip (a : Agreement) (r : Reply) : Bool :=
  let f := replyFrame a r none
  let path := Transport.forwarding 16 1 true
  let acq := borrow liveReply a f atDeadline
  let maxSize := extent a 48
  let shape := if r.result = 1 then Shape.failed else
    if r.result = 2 then .finalControl else .advisoryControl
  let wr := writeOnce (.granted path maxSize) a 48 f.packet.bytes
  (prepareRoute a 48 path).isOk && f.packet.bytes.length == 48 &&
    wr == some (.initialized path f.packet.bytes ⟨.headerOnly, List.range 48, [], []⟩) &&
    wr.bind transmit == some (.sent 1) && acq.report.outcome.toOption == some shape &&
    acq.report.charge.isNone && acq.report.plainWriter.isNone && acq.loan.isNone &&
    acq.image.isSome && acq.staging ++ acq.copies == [48]
#guard extent copyResponse 48 == 50 && threeRows.all (headerRoundTrip copyResponse)
#guard extent emptyResponse 48 == 48 && threeRows.all (headerRoundTrip emptyResponse)
#guard setup copyResponse 1 == some ⟨"r", "U16", .header⟩
#guard !(prepareRoute copyResponse 1 (.forwarding 2 1 true)).isOk
#guard (writeOnce (.granted (.forwarding 2 1 true) 4) copyResponse 1 [0,0,7,0]).isNone
#guard (writeOnce (.granted .owned 48) copyResponse 48
  (replyFrame copyResponse (replyRow 1 0) none).packet.bytes).isNone
#guard (writeOnce (.granted .owned 50) copyResponse 48
  ((replyFrame copyResponse (replyRow 1 0) none).packet.bytes.set 29 4)).isNone

private def alignedReply : Agreement :=
  let i : Identity := ⟨"Padded",8,4,.pair (.field "a" 0 1 1 (.scalar .u8 1 1))
    (.field "b" 4 4 4 (.scalar .u32 1 4)),"le",true⟩
  {copyResponse with
    expected := i,built := i,
    release := some ⟨i,0xf0e2,[⟨0,1⟩,⟨4,4⟩],"e2e-native-v1"⟩}
private def inspectFixture (a : Agreement) (f : Frame) :=
  let n := (deriveID ageKey ageSrc).getD 0
  Replay.Checked.inspectReply (.native ⟨a,ageClient,ageClient.tenure,f,⟨9,some 9⟩⟩)
    ⟨n,[n]⟩ ⟨1,⟨0,1⟩,f.packet.outer⟩ f.packet.bytes 7 7 20 20 false
private def paddedFrame := replyFrame alignedReply (replyRow 0 0) (some [1,0,0,0,2,3,4,5])
#guard inspectFixture alignedReply paddedFrame == some (0,some [1,0,0,0,2,3,4,5])
#guard inspectFixture alignedReply
  {paddedFrame with packet.bytes := paddedFrame.packet.bytes.set 50 123} ==
    some (0,some [1,0,0,0,2,3,4,5])
#guard let bs := paddedFrame.packet.bytes
       let bad := bs.take 40 ++ writeBE 8 (crc (bs.take 40 ++ bs.drop 48)).toNat ++ bs.drop 48
       inspectFixture alignedReply {paddedFrame with packet.bytes := bad} == none
#guard inspectFixture emptyResponse (replyFrame emptyResponse (replyRow 0 0) (some [])) ==
  some (0,some [])
#guard threeRows.all fun r =>
  inspectFixture emptyResponse (replyFrame emptyResponse r none) == some (r.result,none)

private def validResponse := replyFrame copyResponse (replyRow 0 0) (some [7,0])
private def validTie := replyFrame emptyResponse (replyRow 0 0) (some [])
#guard [validResponse, validTie].all fun f =>
  let a := if f.packet.bytes.length == 48 then emptyResponse else copyResponse
  let wr := writeOnce (.granted .owned (extent a 48)) a 48 f.packet.bytes
  (wr.any fun tx => match tx with
    | .initialized _ bs part => part.branch == .value && bs.length == extent a 48
    | _ => false) && wr.bind transmit == some (.sent 1) &&
  (borrow liveReply a f atDeadline).loan.isSome
#guard ((borrow liveReply copyResponse validResponse atDeadline).loan.bind fun (v,l) =>
  readField v l ["val"] 0) == some ⟨.u16,7⟩

private def badIdentifier (a : Agreement) (f : Frame) : Bool :=
  [ {f.packet with encoding := a.encoding + 1}, {f.packet with present := false} ].all fun p =>
    let acq := borrow liveReply a {f with packet := p} atDeadline
    acq.image.isNone && acq.loan.isNone && acq.staging.isEmpty && acq.copies.isEmpty &&
      acq.report.charge == some (Rpc.debit ageKey .unprotected)
#guard badIdentifier copyResponse validResponse && badIdentifier emptyResponse validTie
#guard [copyResponse, emptyResponse].all fun a =>
  threeRows.all fun r => badIdentifier a (replyFrame a r none)

-- Distinguish an acquired writer failure from a private header tie and a later CRC failure.
#guard (let acq := borrow liveReply copyResponse {validResponse with writer := none} atDeadline
  acq.report.charge == some (Rpc.debit ageKey .writer) && acq.report.plainWriter.isNone &&
    acq.image.isNone && acq.copies.isEmpty && acq.loan.isNone)
#guard (let acq := borrow liveReply emptyResponse {validTie with writer := none} atDeadline
  acq.report.charge == some (Rpc.debit ageKey .writer) && acq.report.plainWriter.isNone &&
    acq.staging == [48] && acq.copies.isEmpty && acq.loan.isNone)
#guard (let f := validResponse
  let torn := {f with packet := {f.packet with bytes := f.packet.bytes.set 48 8}}
  let acq := borrow liveReply copyResponse torn atDeadline
  acq.report.charge == some (Rpc.debit ageKey (.wire .corrupt)) && acq.copies == [50] &&
    acq.loan.isNone)


/-! ## Forwarding never lands at the null address -/

/-- The null address `0` is never an eligible forwarding landing address, whatever the route. -/
theorem forwarding_null_refused (a : Agreement) (h align : Nat) (rf : Bool) :
    forwardingOK a h (.forwarding 0 align rf) = false := by
  simp [forwardingOK]

/-- Initialized storage is never transmitted to the null forwarding address. -/
theorem transmit_null_refused (align : Nat) (rf : Bool) (bs : Bytes) (part : Partition) :
    transmit (.initialized (.forwarding 0 align rf) bs part) = none := by
  simp [transmit]

/-- On a plain route (`h = 0`) eligibility does not read the native alignment `A`, which the
sealed rule scopes to protected crossings only
(`req~wire-native-carrier-crossing-alignment-preserved~1`). -/
theorem forwarding_plain_scope (a : Agreement) (addr align : Nat) (rf : Bool) :
    forwardingOK a 0 (.forwarding addr align rf) =
      (rf && decide (addr > 0 ∧ align > 0 ∧ addr % align = 0)) := by
  simp [forwardingOK]

/-! ## Padding-independent, header-exact readable comparison -/

/-- `sameReadable` is exactly: equal wire header bytes, a flattenable layout and agreement on
every readable field span (`SameFields`, which includes equal length). -/
theorem sameReadable_iff (m : Mode) (a : Agreement) (b₁ b₂ : Bytes) :
    sameReadable m a b₁ b₂ = true ↔
      b₁.take (header m) = b₂.take (header m) ∧
      (flatten [] 0 a.expected.size a.expected.layout).isSome = true ∧
      SameFields m a b₁ b₂ := by
  unfold sameReadable SameFields
  cases hf : flatten [] 0 a.expected.size a.expected.layout with
  | none => simp
  | some fields =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Option.isSome_some,
      Option.some.injEq, true_and]
    constructor
    · rintro ⟨⟨hl, hh⟩, hall⟩
      exact ⟨hh, hl, fun fs leaf hfs hleaf => by subst hfs; exact hall leaf hleaf⟩
    · rintro ⟨hh, hl, hall⟩
      exact ⟨⟨hl, hh⟩, fun leaf hleaf => hall fields leaf rfl hleaf⟩

/-- Header bytes are never dropped from the comparison: any difference in `[0, header m)`
refuses the binding. -/
theorem sameReadable_header_exact (m : Mode) (a : Agreement) (b₁ b₂ : Bytes)
    (diff : b₁.take (header m) ≠ b₂.take (header m)) : sameReadable m a b₁ b₂ = false := by
  cases h : sameReadable m a b₁ b₂ with
  | false => rfl
  | true => exact absurd ((sameReadable_iff m a b₁ b₂).mp h).1 diff

/-- Padding-only variation never changes the comparison: images with equal headers that agree
on every readable span compare equal. -/
theorem sameReadable_padding_independent (m : Mode) (a : Agreement) (b₁ b₂ : Bytes)
    (flat : (flatten [] 0 a.expected.size a.expected.layout).isSome = true)
    (hdr : b₁.take (header m) = b₂.take (header m)) (same : SameFields m a b₁ b₂) :
    sameReadable m a b₁ b₂ = true :=
  (sameReadable_iff m a b₁ b₂).mpr ⟨hdr, flat, same⟩

/-- An unflattenable layout fails closed. -/
theorem sameReadable_unflattenable (m : Mode) (a : Agreement) (b₁ b₂ : Bytes)
    (bad : flatten [] 0 a.expected.size a.expected.layout = none) :
    sameReadable m a b₁ b₂ = false := by
  simp [sameReadable, bad]

namespace W0DPadding

/-- A 32-bit `reading` at offset 4 of an 8-byte value: bytes 0 to 3 are padding. -/
private def padIdent : Identity :=
  ⟨"Pad", 8, 4, .field "reading" 4 4 4 (.scalar .u32 1 4), "abi", true⟩
private def padAgr : Agreement :=
  ⟨"pad", padIdent, padIdent, 0xf0e2, none, 1, ⟨some 0xf0e2, []⟩, .copy 1024 64 true true,
    none, none⟩

/-- NP1 regression: two images differing only in their four padding bytes compare equal,
although their raw bytes differ; a change to the readable field or the length compares
unequal. -/
theorem padding_only_regression :
    sameReadable .plain padAgr [9, 0, 0, 0, 1, 2, 3, 4] [0xff, 0xff, 0xff, 0xff, 1, 2, 3, 4] =
      true ∧
    ([9, 0, 0, 0, 1, 2, 3, 4] : Bytes) ≠ [0xff, 0xff, 0xff, 0xff, 1, 2, 3, 4] ∧
    sameReadable .plain padAgr [9, 0, 0, 0, 1, 2, 3, 4] [9, 0, 0, 0, 1, 2, 3, 5] = false ∧
    sameReadable .plain padAgr [9, 0, 0, 0, 1, 2, 3, 4] [9, 0, 0, 0, 1, 2, 3, 4, 0] = false := by
  decide +kernel

end W0DPadding

/-! ## Exclusive custody of writable copy destinations -/

/-- Interval overlap is symmetric. -/
theorem rangesOverlap_comm (x y : Nat × Nat) : rangesOverlap x y = rangesOverlap y x := by
  simp [rangesOverlap, and_comm]

/-- Every copy destination interval (including zero-sized allocations with `cap = 0`) overlaps
itself, preventing concurrent ZST destination aliasing at the same address. -/
theorem rangesOverlap_refl (x : Nat × Nat) : rangesOverlap x x = true := by
  simp [rangesOverlap]
  omega

/-- A nonempty interval overlaps itself. -/
theorem rangesOverlap_self (x : Nat × Nat) (_pos : 0 < x.2) : rangesOverlap x x = true :=
  rangesOverlap_refl x

#guard rangesOverlap (0x1000, 0) (0x1000, 0) &&
  rangesOverlap (0x1000, 0) (0x1000, 8) &&
  !rangesOverlap (0x1000, 0) (0x1001, 0) &&
  !rangesOverlap (0x1000, 4) (0x1004, 0)

/-- Once a live copy lease is recorded at a vacant key, no lease whose destination overlaps it
is admitted. -/
theorem addLive_blocks_overlap {store : LeaseStore} {live : DestinationLedger} {l l₂ : Lease}
    {r r₂ : Nat × Nat} (vacant : store l.identity = none) (lv : l.live = true)
    (hd : l.destination = some r) (hd₂ : l₂.destination = some r₂)
    (ov : rangesOverlap r r₂ = true) :
    admitsDestination (addLive store live l) l₂ = false := by
  simp [admitsDestination, addLive, vacant, hd, lv, hd₂, destinationFree, ov]

/-- Exclusive installation refuses a lease whose destination overlaps a live one. -/
theorem installExclusive_refuses {store : LeaseStore} {live : DestinationLedger} {l : Lease}
    (held : admitsDestination live l = false) : installExclusive store live l = none := by
  simp [installExclusive, held]

/-- A direct lease reserves no writable destination and is always admitted. -/
theorem admitsDestination_direct (live : DestinationLedger) (l : Lease) (t : Trust)
    (direct : l.path = .direct t) : admitsDestination live l = true := by
  simp [admitsDestination, Lease.destination, direct]

/-- Two leases on one copy route (for example consecutive source generations, or distinct
source keys with the same setup-fixed destination) share their destination, so after the first
is recorded live the second is refused. -/
theorem same_copy_route_second_refused {store : LeaseStore} {live : DestinationLedger}
    {l₁ l₂ : Lease} {d cap : Nat} {res₁ st₁ res₂ st₂ : Bool}
    (p₁ : l₁.path = .copy d cap res₁ st₁) (p₂ : l₂.path = .copy d cap res₂ st₂)
    (pos : 0 < cap) (vacant : store l₁.identity = none) (lv : l₁.live = true) :
    admitsDestination (addLive store live l₁) l₂ = false :=
  addLive_blocks_overlap vacant lv (by simp [Lease.destination, p₁])
    (by simp [Lease.destination, p₂]) (rangesOverlap_self (d, cap) pos)

/-- The empty destination ledger holds no live destination: every interval is free. -/
theorem destinationFree_empty (r : Nat × Nat) : destinationFree ([] : DestinationLedger) r = true :=
  rfl

/-- A released immediate return frees exactly the destinations recorded for its key. -/
theorem dropLive_immediate (live : DestinationLedger) (k : Key) :
    dropLive live k true = live.filter (fun e => e.1 != k) := rfl

/-- (judged issuance) A lease issued outside `borrow` is issued only after the neutral
Value judgement of its image: on a copy route whose destination backs the identity, from an
admitted extent selecting the Value branch on that image, under matching writer evidence and an
`A`-aligned inner offset, with the neutral wire stage accepting the packet as a Value shape. The
lease is then the held lease of exactly that identity, path, image, layout and route header.
Issuance returns a lease and no copy trace, so it adds no copy pass to the acquiring transition's
own single pass. -/
theorem issueJudged_spec (m : Mode) (a : Agreement) (k : Key) (control : Rpc.Packet)
    (writer : Option Writer) (image : Bytes) (l : Lease)
    (h : issueJudged m a k control writer image = some l) :
    (∃ dest cap res st, a.path = .copy dest cap res st ∧ k.backing = dest ∧
      (admittedExtent m a image.length).any (fun x => decide (x.branch image = .value)) = true ∧
      writer.any (matchesWriter a) = true ∧
      (dest + offset a (header m)) % a.expected.alignment = 0 ∧
      ∃ s, (wireCheck m a {control with bytes := image}).outcome = .ok s ∧ s.value = true) ∧
    l.identity = k ∧ l.path = a.path ∧ l.bytes = image ∧ l.owner = .held ∧
      l.layout = a.expected ∧ l.headerLen = header m ∧ l.destination.isSome = true := by
  simp only [issueJudged, Option.map_eq_some_iff] at h
  obtain ⟨s, hs, rfl⟩ := h
  cases hp : a.path with
  | direct d => simp [privateValue, hp] at hs
  | copy dest cap res st =>
    simp only [privateValue, hp] at hs
    split at hs
    next g =>
      split at hs
      next s' hw =>
        split at hs
        next hv =>
          refine ⟨⟨dest, cap, res, st, rfl, g.2.2.1, g.2.2.2.2.1, g.2.2.2.2.2.1,
            g.2.2.2.2.2.2, s', hw, hv⟩, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
          simp [Lease.destination]
        next => cases hs
      next => cases hs
    next => cases hs

/-- A judged lease rests on a fully set-up copy route whose destination
holds its image. The neutral setup of the agreement passed (`setup a (header m) = none`), so the
destination is reserved, race-free, non-null and `A`-aligned for a nonzero `A` and its capacity
holds the full extent `E`. On the unprotected route the control data carried a present payload
with the agreed identifier. The identity is backed by that destination, and the held image fits
the writable interval `(dest, cap)` that the lease records for custody. -/
theorem issueJudged_destination (m : Mode) (a : Agreement) (k : Key) (control : Rpc.Packet)
    (writer : Option Writer) (image : Bytes) (l : Lease)
    (h : issueJudged m a k control writer image = some l) :
    setup a (header m) = none ∧
      (header m ≠ 0 ∨ (control.present = true ∧ control.encoding = a.encoding)) ∧
      ∃ dest cap res st, a.path = .copy dest cap res st ∧ res = true ∧ st = true ∧
        l.destination = some (dest, cap) ∧ k.backing = dest ∧ dest ≠ 0 ∧
        a.expected.alignment ≠ 0 ∧ dest % a.expected.alignment = 0 ∧
        extent a (header m) ≤ cap ∧ l.bytes.length ≤ cap := by
  simp only [issueJudged, Option.map_eq_some_iff] at h
  obtain ⟨s, hs, rfl⟩ := h
  cases hp : a.path with
  | direct d => simp [privateValue, hp] at hs
  | copy dest cap res st =>
    simp only [privateValue, hp] at hs
    split at hs
    next g =>
      have su : setup a (header m) = none := Option.isNone_iff_eq_none.mp g.1
      obtain ⟨r, t, -, d0, da, ext⟩ := setup_copy_capacity a (header m) dest cap res st hp su
      exact ⟨su, g.2.1, dest, cap, res, st, rfl, r, t, by simp [Lease.destination],
        g.2.2.1, d0, (setup_boundaries a _ su).2.1, da, ext, g.2.2.2.1⟩
    next => cases hs

/-- A judged lease never holds more bytes than the capacity of the
destination interval it records for custody, so a zero-capacity or undersized destination never
holds a nonempty image. -/
theorem issueJudged_fits (m : Mode) (a : Agreement) (k : Key) (control : Rpc.Packet)
    (writer : Option Writer) (image : Bytes) (l : Lease)
    (h : issueJudged m a k control writer image = some l) :
    ∃ dest cap, l.destination = some (dest, cap) ∧ l.bytes.length ≤ cap ∧
      (l.bytes ≠ [] → 0 < cap) := by
  obtain ⟨-, -, dest, cap, -, -, -, -, -, hd, -, -, -, -, -, fit⟩ :=
    issueJudged_destination m a k control writer image l h
  refine ⟨dest, cap, hd, fit, fun ne => ?_⟩
  have pos : l.bytes.length ≠ 0 := fun z => ne (List.eq_nil_of_length_eq_zero z)
  omega

/-- (failed setup) An agreement that fails neutral setup issues no lease. -/
theorem issueJudged_setup_refused (m : Mode) (a : Agreement) (k : Key) (control : Rpc.Packet)
    (writer : Option Writer) (image : Bytes) {issue : SetupIssue}
    (bad : setup a (header m) = some issue) :
    issueJudged m a k control writer image = none := by
  cases h : issueJudged m a k control writer image with
  | none => rfl
  | some l =>
    have su := (issueJudged_destination m a k control writer image l h).1
    rw [bad] at su
    cases su

/-- (undersized destination) An image longer than the capacity of the
route's destination issues no lease, so neither a zero-capacity destination nor one smaller than
the image receives a held lease of it. -/
theorem issueJudged_capacity_refused (m : Mode) (a : Agreement) (k : Key) (control : Rpc.Packet)
    (writer : Option Writer) (image : Bytes) {dest cap : Nat} {res st : Bool}
    (hp : a.path = .copy dest cap res st) (bad : cap < image.length) :
    issueJudged m a k control writer image = none := by
  cases h : issueJudged m a k control writer image with
  | none => rfl
  | some l =>
    obtain ⟨-, -, d, c, r, t, hp', -, -, -, -, -, -, -, -, fit⟩ :=
      issueJudged_destination m a k control writer image l h
    have hb := (issueJudged_spec m a k control writer image l h).2.2.2.1
    rw [hp] at hp'
    cases hp'
    rw [hb] at fit
    omega

/-- (plain metadata) On the unprotected route, control data with an absent payload
or a foreign identifier issues no lease. -/
theorem issueJudged_plain_metadata_refused (m : Mode) (a : Agreement) (k : Key)
    (control : Rpc.Packet) (writer : Option Writer) (image : Bytes) (plain : header m = 0)
    (bad : control.present = false ∨ control.encoding ≠ a.encoding) :
    issueJudged m a k control writer image = none := by
  cases h : issueJudged m a k control writer image with
  | none => rfl
  | some l =>
    obtain ⟨-, hmeta, -⟩ := issueJudged_destination m a k control writer image l h
    rcases hmeta with np | ⟨pr, enc⟩
    · exact absurd plain np
    · rcases bad with b | b
      · rw [pr] at b; cases b
      · exact absurd enc b

/-- A direct route issues no judged lease. -/
theorem issueJudged_direct (m : Mode) (a : Agreement) (k : Key) (control : Rpc.Packet)
    (writer : Option Writer) (image : Bytes) {d : Trust} (hp : a.path = .direct d) :
    issueJudged m a k control writer image = none := by
  simp [issueJudged, privateValue, hp]

/-- (invalid extent) An image whose length is not an admitted extent of the route
issues no lease, whatever identity, control data and writer evidence accompany it. -/
theorem issueJudged_extent_refused (m : Mode) (a : Agreement) (k : Key) (control : Rpc.Packet)
    (writer : Option Writer) (image : Bytes) (bad : admittedExtent m a image.length = none) :
    issueJudged m a k control writer image = none := by
  cases h : issueJudged m a k control writer image with
  | none => rfl
  | some l =>
    obtain ⟨⟨_, _, _, _, _, _, ext, -⟩, -⟩ := issueJudged_spec m a k control writer image l h
    rw [bad] at ext
    cases ext

/-- (foreign destination) An identity not backed by the route's setup-fixed private
destination issues no lease. -/
theorem issueJudged_backing_refused (m : Mode) (a : Agreement) (k : Key) (control : Rpc.Packet)
    (writer : Option Writer) (image : Bytes) {dest cap : Nat} {res st : Bool}
    (hp : a.path = .copy dest cap res st) (bad : k.backing ≠ dest) :
    issueJudged m a k control writer image = none := by
  cases h : issueJudged m a k control writer image with
  | none => rfl
  | some l =>
    obtain ⟨⟨d, _, _, _, hp', hb, -⟩, -⟩ := issueJudged_spec m a k control writer image l h
    rw [hp] at hp'
    cases hp'
    exact absurd hb bad

/-- (refused writer) Writer evidence that does not match the agreement issues no
lease. -/
theorem issueJudged_writer_refused (m : Mode) (a : Agreement) (k : Key) (control : Rpc.Packet)
    (writer : Option Writer) (image : Bytes) (bad : writer.any (matchesWriter a) = false) :
    issueJudged m a k control writer image = none := by
  cases h : issueJudged m a k control writer image with
  | none => rfl
  | some l =>
    obtain ⟨⟨_, _, _, _, _, _, _, hw, -⟩, -⟩ := issueJudged_spec m a k control writer image l h
    rw [bad] at hw
    cases hw

/-- (wire refusal) An image whose packet the neutral wire stage refuses issues no
lease. -/
theorem issueJudged_wire_refused (m : Mode) (a : Agreement) (k : Key) (control : Rpc.Packet)
    (writer : Option Writer) (image : Bytes) {why : Refusal}
    (bad : (wireCheck m a {control with bytes := image}).outcome = .error why) :
    issueJudged m a k control writer image = none := by
  cases h : issueJudged m a k control writer image with
  | none => rfl
  | some l =>
    obtain ⟨⟨_, _, _, _, _, _, _, _, _, s, hw, -⟩, -⟩ :=
      issueJudged_spec m a k control writer image l h
    rw [bad] at hw
    cases hw

theorem tombstone_excluded (store : LeaseStore) (live : DestinationLedger) (l old : Lease)
    (occupied : store l.identity = some old) : installExclusive store live l = none := by
  simp [installExclusive, occupied]

end UPProtocol.Wires.Native

namespace UPProtocol.Wires.Native.Checked

open E2E

/-- Raw syntax cannot grant two distinct fields the same logical name. -/
theorem duplicate_name (w a off : Nat) (m : Member) (ms : List Member) (names : List String)
    (n : String) (found : memberName m.name = some n) (dup : n ∈ names) :
    expandFields w a (m :: ms) off names = none := by
  simp [expandFields, found, guard, dup]

/-- Fingerprint equality alone never authorizes a different structure. -/
theorem layout_identity (x y : List Member) (i j : Identity) (w a : Nat)
    (h : layoutAgrees x y i j w a) : i = j ∧ x = y := by
  simp only [layoutAgrees, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1.1.1.1,h.1.1.1.1.1.1.2⟩

/-- Disjointness is useful only after both end calculations have succeeded. -/
theorem both_ends (top x y c d n a : Nat) (h : copyOK top x y c d n a) :
    x + n ≤ top + 1 ∧ y + n ≤ top + 1 ∧ (n = 0 ∨ x + n ≤ y ∨ y + n ≤ x) := by
  simp [copyOK, rangeOK] at h
  omega

/-- No request can be initialized as a header-only response. -/
theorem request_value (e : Nat) (bs : Bytes) : branchFor (some .request) e bs ≠ some .headerOnly :=
  by simp [branchFor, guard, bind, Option.bind]; split <;> simp; split <;> simp

/-- Both plain and protected issue reject a future creation time. -/
theorem future_refused (pr : PreparedRoute) (r : Option Kind) (bs : Bytes) (i n c ttl : Nat)
    (h : n < c) : issueChecked pr r bs i n c ttl = none := by
  simp [issueChecked, guard, Nat.not_le.mpr h]

/-- The physical return path can revoke a stale copy even with its old generation. -/
theorem detached_read (m : Mode) (a : Agreement) (f : Frame) (w : Wait)
    (c t : Option Nat) (store : LeaseStore) (k : Key) (name : List String) (i : Nat)
    (h : store k = none) : readChecked m a f w c t store k name i = none := by
  simp [readChecked, guard, h, readInStore]

private def members : List Member := [⟨"x",.u8,1⟩,⟨"wide",.u64,1⟩]
#guard expandFields 99 4 members 0 [] ==
  some ([⟨["x"],.u8,⟨0,1⟩⟩,⟨["wide"],.u64,⟨4,8⟩⟩],12)
#guard (expandFields 99 8 members 0 []).map Prod.snd == some 16
#guard expandFields 99 4 [⟨"x",.u8,1⟩,⟨"r#x",.u8,1⟩] 0 [] == none
#guard memberName "r#gen" == some "gen" && memberName "x.y" == none
#guard !rangeOK 255 256 0 0 && rangeOK 255 255 1 1
#guard !copyOK 255 254 4 4 4 4 4 && !copyOK 255 4 254 4 4 4 1
#guard copyOK 255 4 8 4 4 4 4 && !copyOK 255 4 7 4 4 4 1
#guard branchFor (some .request) 48 (List.replicate 48 0) == none
#guard branchFor none 0 [] == some .value

/-- Valid identifiers are bounded after removal of the raw prefix. -/
theorem name_size (raw n : String) (h : memberName raw = some n) : n.utf8ByteSize ≤ 128 := by
  simp [memberName, guard, bind, Option.bind] at h
  split at h <;> simp_all

#guard memberName "expect" == some "expect" && memberName "aé" == none
#guard memberName "'a" == none && memberName "a#" == none

/-- Flat C fields cannot smuggle a union into a fixed-array agreement. -/
theorem no_union (r a k : Nat) (x y : Layout) :
    structuredWith r a k (.union x y) = none := by simp [structuredWith]

/-- The rounded ABI object fits the addressable target range. -/
theorem rounded_size (x y : List Member) (i j : Identity) (w a : Nat)
    (h : layoutAgrees x y i j w a) : i.size ≤ 2^(w-1)-1 := by
  simp only [layoutAgrees, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

end UPProtocol.Wires.Native.Checked

namespace UPProtocol.Wires.Replay.Checked

open E2E

/-- Already consumed replies cannot expose a second body. -/
theorem once_only (g : ReplyGrammar) (n : Numbers) (c : Call) (bs : Bytes) (a b e t : Nat) :
    inspectReply g n c bs a b e t true = none := by simp [inspectReply, guard]

/-- Both grammars require the live owner, exact echo and inclusive deadline. -/
theorem reply_checked (g : ReplyGrammar) (n : Numbers) (c : Call) (bs : Bytes) (a b e t : Nat)
    (used : Bool) (r : Nat × Option Bytes) (h : inspectReply g n c bs a b e t used = some r) :
    a = b ∧ used = false ∧ t ≤ e ∧ echoes c bs := by
  simp [inspectReply, guard] at h
  split at h
  · next ok =>
      refine ⟨ok.1.1,ok.1.2,ok.2,?_⟩
      cases he : echoes c bs
      · simp [he, Option.bind, failure] at h
        repeat' first | contradiction | split at h
      · rfl
  · contradiction

/-- A native refusal has exactly the header and no application or control body. -/
theorem native_refusal (n : NativeReply) (row : Nat) (bs : Bytes) (h : row ≠ 0) :
    checkedReplyBody (.native n) row bs = some none ↔ bs = [] := by
  cases bs <;> simp [checkedReplyBody, h, guard, failure]

/-- Exact serialized dispatch, including all failures and header-only rows. -/
theorem serialized_agreement (v : Bytes → Bool) (err ctrl : Option (Bytes → Bool))
    (n : Numbers) (c : Call) (bs : Bytes) (owner now : Nat) (echo : echoes c bs) :
    let g := ReplyGrammar.serialized v err ctrl
    inspectReply g n c bs owner owner now now false =
      if verifySerialized .response n bs = none then
        (checkedReplyBody g (field bs 29 1) (bs.drop 48)).map (field bs 29 1,·)
      else none := by
  by_cases h : verifySerialized .response n bs = none
  · simp [inspectReply,guard,echo,h]
    cases checkedReplyBody (.serialized v err ctrl) (field bs 29 1) (bs.drop 48) <;> rfl
  · simp [inspectReply,guard,echo,h]

/-- Both successful Values and header-only refusals use the same native receiver. -/
theorem native_agreement (x : NativeReply) (n : Numbers) (c : Call) (bs : Bytes)
    (owner now : Nat) (echo : echoes c bs) :
    inspectReply (.native x) n c bs owner owner now now false =
      (inspectNative x n bs owner now).map (field bs 29 1,·) := by
  simp [inspectReply,guard,echo]
  cases inspectNative x n bs owner now <;> rfl

/-- A verified, tied native Value with its held loan exposes precisely the ABI image
with non-meaningful padding cleared, including the size-zero case. -/
theorem native_value (x : NativeReply) (n : Numbers) (c : Call) (now : Nat)
    (bound : bindSource x.client.plan x.frame.packet.sender = .bound n)
    (echo : echoes c x.frame.packet.bytes)
    (row : field x.frame.packet.bytes 29 1 = 0) :
    let f := x.frame
    let w := Native.Wait.bounded x.operation (some ⟨x.client.deadline,some now⟩)
    let acq := Native.borrow (.reply x.client x.tie) x.agreement f w
    ∀ v l, acq.report.outcome = .ok .responseValue → acq.loan = some (v,l) →
      l.identity = Native.key f x.agreement.path → l.owner = .held →
      let body := l.bytes.drop (Native.offset x.agreement 48)
      body.length = x.agreement.expected.size →
      inspectReply (.native x) n c f.packet.bytes f.generation f.generation now now false =
        some (0,some (Native.emitNative x.agreement.expected (some body))) := by
  intro f w acq v l ok loan key held body len
  rw [native_agreement _ _ _ _ _ _ echo]
  unfold acq w f at ok loan
  simp only [body,List.length_drop] at len
  simp [f,body,inspectNative,guard,bound,ok,loan,key,held,row,checkedReplyBody,len]

/-- A verified refusal has no loan and no bytes beyond the response header. -/
theorem native_header (x : NativeReply) (n : Numbers) (c : Call) (now : Nat) (sh : Native.Shape)
    (bound : bindSource x.client.plan x.frame.packet.sender = .bound n)
    (echo : echoes c x.frame.packet.bytes) (refusal : sh ≠ .responseValue)
    (row : field x.frame.packet.bytes 29 1 ≠ 0) (size : x.frame.packet.bytes.length = 48) :
    let f := x.frame
    let w := Native.Wait.bounded x.operation (some ⟨x.client.deadline,some now⟩)
    let acq := Native.borrow (.reply x.client x.tie) x.agreement f w
    acq.report.outcome = .ok sh → acq.loan = none →
      inspectReply (.native x) n c f.packet.bytes f.generation f.generation now now false =
        some (field f.packet.bytes 29 1,none) := by
  intro f w acq ok loan
  rw [native_agreement _ _ _ _ _ _ echo]
  unfold acq w f at ok loan
  have empty := List.drop_eq_nil_of_le (show x.frame.packet.bytes.length ≤ 48 by omega)
  simp [f,inspectNative,guard,bound,ok,loan,refusal,row,checkedReplyBody,empty]

/-- A native loan can never repair a wire refusal. -/
theorem native_wire_refused (x : NativeReply) (n : Numbers) (bs : Bytes) (owner now : Nat)
    (why : Native.Refusal)
    (bad : (Native.verifyReplyWire x.client x.agreement x.frame.packet).outcome = .error why) :
    inspectNative x n bs owner now = none := by
  let w := Native.Wait.bounded x.operation (some ⟨x.client.deadline,some now⟩)
  have refused : ∀ sh, (Native.borrow (.reply x.client x.tie) x.agreement x.frame w).report.outcome
      ≠ .ok sh := by
    intro sh
    rw [Native.borrow_report]
    simp only [Native.assessWithAge,Native.timedReply]
    split
    · simp [Native.reject]
    · simp only [Native.screened]
      split <;> try simp [Native.reject]
      simp only [Native.inspectArrival]
      split <;> try simp [Native.reject]
      split <;> simp [Native.wireCheck,bad]
  cases h : (Native.borrow (.reply x.client x.tie) x.agreement x.frame w).report.outcome with
  | ok sh => exact False.elim (refused sh h)
  | error err =>
    unfold w at h
    simp [inspectNative,guard,h]

end UPProtocol.Wires.Replay.Checked
