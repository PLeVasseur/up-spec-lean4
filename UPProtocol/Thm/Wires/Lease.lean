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
to its admitted source; `reachable_forwarding_aligned` lands protected forwarding at `A`.
`released_unreadable`, `exact_tie`, `nested_wait_enclosing_immutable`,
`aged_reply_no_view_call_pending`, `read_field_padding_invariant`,
`read_in_store_padding_invariant`, `rejected_setup_no_write`, `rejected_setup_no_prepare`,
and `prepared_reachable_sent_from_producer` cover release, clock boundaries, nested waits,
response age, padding independence, and route-prepared transmission.

## up-spec References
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
the enclosing operation pending for its own acceptance event. -/
theorem nested_grant_keeps_enclosing_pending (w : Wait) :
    settleNested .pending w .success = .pending := rfl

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

/-- The staged extent of native admission is recorded exactly when the pre-copy admission
passed. -/
theorem inspect_staged (m : Mode) (a : Agreement) (f : Frame) :
    (inspectArrival m a f).staged = (precopy m a f).toOption := by
  unfold inspectArrival
  cases precopy m a f <;> rfl

/-- A staged report certifies that the arrival passed the pre-copy admission on its original
storage with exactly that classification. -/
theorem assess_staged (m : Mode) (a : Agreement) (f : Frame) (now : Option Nat)
    (op : Unit → Bool) (created ttl : Option Nat) (x : AdmittedExtent)
    (h : (assessWithAge m a f now op created ttl).staged = some x) :
    precopy m a f = .ok x := by
  have key : (precopy m a f).toOption = some x := by
    cases m <;> simp only [assessWithAge, assess, timedReply, screened] at h <;>
      (repeat' split at h) <;> simp_all [reject, inspect_staged, Rpc.screen_eq_checked]
  cases hp : precopy m a f <;> simp_all [Except.toOption]

/-- A pre-copy refusal yields a refused report. -/
theorem assess_precopy_error (m : Mode) (a : Agreement) (f : Frame) (now : Option Nat)
    (op : Unit → Bool) (created ttl : Option Nat) (why : Refusal)
    (fail : precopy m a f = .error why) :
    (assessWithAge m a f now op created ttl).outcome.toOption = none := by
  cases m <;> simp only [assessWithAge, assess, timedReply, screened] <;>
    (repeat' split) <;>
    simp_all [reject, inspectArrival, Except.toOption, Rpc.screen_eq_checked]

/-- No private image exists after a pre-copy refusal. -/
theorem acquire_private_none_of_error (m : Mode) (a : Agreement) (f : Frame) (why : Refusal)
    (fail : precopy m a f = .error why) : acquirePrivate m a f = none := by
  unfold acquirePrivate
  split
  · rfl
  · simp_all

/-- A direct route never has a private image. -/
theorem acquire_private_direct (m : Mode) (a : Agreement) (f : Frame) (t : Trust)
    (path : a.path = .direct t) : acquirePrivate m a f = none := by
  unfold acquirePrivate
  split
  · rfl
  · split
    · rfl
    · simp_all

/-- Without an image there is neither staging nor copying. -/
theorem copy_trace_none (r : Report) :
    copyTrace (m := m) (a := a) (f := f) r none = ([], []) := by
  unfold copyTrace
  split <;> simp_all

/-- `no_copy_on_precheck_failure` (PRECHECK B07/B08, ODD-B-B08): when the neutral pre-copy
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
  · unfold borrow
    dsimp only
    split
    · rfl
    · rename_i shape accepted
      rw [accepted] at hErr
      contradiction

/-- `direct_read_from_arrival` (PRECHECK B08): on a direct route a lease holds exactly the
arrival's bytes under the arrival's storage key, with no image, staging or copy, so every
field read through it comes from the arrival frame (`req~wire-native-receive-view~1`). -/
theorem direct_read_from_arrival (m : Mode) (a : Agreement) (f : Frame) (w : Wait)
    (created ttl : Option Nat) (t : Trust) (path : a.path = .direct t) (v : View m a f)
    (l : Lease) (hl : (borrow m a f w created ttl).loan = some (v, l)) :
    l.bytes = f.packet.bytes ∧ l.identity = key f a.path ∧
      (borrow m a f w created ttl).image = none ∧ (borrow m a f w created ttl).copies = [] := by
  have hd := acquire_private_direct m a f t path
  refine ⟨?_, ?_, by simp [borrow, hd], by simp [borrow, hd, copy_trace_none]⟩ <;>
  · unfold borrow at hl
    simp only [hd, ite_self, Option.map_none, Option.getD_none] at hl
    split at hl
    · cases hl
    · split at hl
      · cases hl; rfl
      · cases hl

/-- `copy_origin_bound` (PRECHECK B07/B08, ODD-B-B08): a copy-route image exists only after the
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
  have hstaged : ((assessWithAge m a f (wallReading w) (fun _ => eventOK m w) created
      ttl).staged).isSome = true := by
    cases hs : (assessWithAge m a f (wallReading w) (fun _ => eventOK m w) created ttl).staged
    · simp [borrow, hs] at h
    · rfl
  refine ⟨cw.origin, cw.admitted, hcap, ?_, ?_⟩
  · have hi : (borrow m a f w created ttl).image = some cw := h
    simp only [borrow] at hi ⊢
    rw [hi]
    unfold copyTrace
    cases hs : (assessWithAge m a f (wallReading w) (fun _ => eventOK m w) created ttl).staged
    · simp [hs] at hstaged
    · rename_i x
      cases x <;> simp [cw.origin]
  · intro v l hl
    have hi : (borrow m a f w created ttl).image = some cw := h
    simp only [borrow] at hi hl
    rw [hi] at hl
    simp only [Option.map_some, Option.getD_some] at hl
    split at hl
    · cases hl
    · split at hl
      · cases hl; rfl
      · cases hl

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
    simp [screened, Rpc.screen, v, h, reject, Except.toOption]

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
  unfold borrow
  dsimp only
  split
  · rfl
  · rename_i shape accepted
    rw [accepted] at hErr
    contradiction

/-- A caller-supplied later limit cannot make a late native reply readable. -/
theorem late_no_view (c : Rpc.Client) (t : Rpc.Tenure) (a : Agreement) (f : Frame)
    (w : Wait) (n : Nat) (observed : wallReading w = some n) (late : c.deadline < n)
    (created ttl : Option Nat := none) :
    (borrow (.reply c t) a f w created ttl).loan = none := by
  apply borrow_loan_none_of_error
  have h := late_no_result_with_age c t a f n (fun _ => eventOK (.reply c t) w) created ttl late
  simpa [assessWithAge, observed] using h

/-- (`LRC-58` / `03:W10`): when a correlated native reply from a declared member is observed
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
    simp [assessWithAge, hWall, timedReply, hCorr, hVerdict, screened, Rpc.screen,
      Rpc.Screen.trace, hMem, reject, lateRefusal, callCause, Rpc.Failure.chargesFrame,
      Rpc.step, Rpc.refuse, Rpc.claimed, token.pending, Except.toOption]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply borrow_loan_none_of_error
    simp [hRep, reject, Except.toOption]
  · rw [borrow_report, hRep]; rfl
  · rw [borrow_report, hRep]
  · rw [borrow_report, hRep]
    simp [Rpc.refuse, Rpc.claimed, token.pending]

/-- (`LRC-58` / `03:W10`): an aged reply never produces a readable loan, whether or not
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
      simp [hVerdict, screened, Rpc.screen, hMem, reject, Except.toOption]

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

/-- Exact characterization of one in-place write: a granted slot of exactly `extent a h`, a valid
setup, an eligible forwarding path, the layout partition and a full-length write. -/
theorem write_once_eq_some (tx out : Tx) (a : Agreement) (h : Nat) (bs : Bytes) :
    writeOnce tx a h bs = some out ↔
      ∃ path part, tx = .granted path (extent a h) ∧ setup a h = none ∧
        forwardingOK a h path = true ∧ layoutPartition a h = some part ∧
        bs.length = extent a h ∧ out = .initialized path bs part := by
  cases tx with
  | granted path n =>
    unfold writeOnce
    simp only [Option.bind_eq_bind, guard, Option.pure_def]
    by_cases hs : setup a h = none
    · by_cases hf : forwardingOK a h path = true
      · cases hp : layoutPartition a h with
        | none =>
          simp only [hs, hf, ↓reduceIte, Option.bind_some, Option.bind_none]
          constructor
          · intro c; cases c
          · rintro ⟨_, _, _, _, _, hp', _⟩
            cases hp'
        | some part =>
          by_cases hz : bs.length = n ∧ n = extent a h
          · obtain ⟨h1, h2⟩ := hz
            subst h2
            simp only [hs, hf, h1, and_self, ↓reduceIte, Option.bind_some, Option.some.injEq]
            constructor
            · intro e
              subst e
              refine ⟨path, part, ?_⟩
              simp_all
            · rintro ⟨_, _, ht, -, -, hp', -, ho⟩
              cases ht; cases hp'; exact ho.symm
          · simp only [hs, hf, ↓reduceIte, Option.bind_some, hz, failure, Option.bind_none]
            constructor
            · intro c; cases c
            · rintro ⟨_, _, ht, _, _, _, hl, _⟩
              cases ht
              exact absurd ⟨hl, rfl⟩ hz
      · simp only [hs, hf, ↓reduceIte, Option.bind_some, failure]
        constructor
        · intro c; cases c
        · rintro ⟨_, _, ht, _, hf', _⟩
          cases ht
          exact absurd hf' hf
    · simp only [hs, ↓reduceIte, failure, Option.bind_none]
      constructor
      · intro c; cases c
      · rintro ⟨_, _, _, hs', _⟩
        exact hs'.elim
  | _ => simp [writeOnce]

/-- Only a write of exactly the layout partition of a setup-validated `extent a h` grant
produces sendable storage, and the initialized state retains that partition. -/
theorem write_complete (tx out : Tx) (a : Agreement) (h : Nat) (bs : Bytes)
    (ok : writeOnce tx a h bs = some out) :
    ∃ path part, out = .initialized path bs part ∧ setup a h = none ∧
      layoutPartition a h = some part ∧ bs.length = extent a h := by
  obtain ⟨path, part, _, hs, _, hp, hl, ho⟩ := (write_once_eq_some tx out a h bs).mp ok
  exact ⟨path, part, ho, hs, hp, hl⟩

/-- ODD-B-B09: the raw write path enforces forwarding eligibility, including the agreed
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

/-- (`LRC-61` / `03:W13`): an agreement that fails `setup` can never initialize a grant. -/
theorem rejected_setup_no_write (tx : Tx) (a : Agreement) (h : Nat) (bs : Bytes)
    (issue : SetupIssue) (hBad : setup a h = some issue) :
    writeOnce tx a h bs = none := by
  cases tx <;> simp [writeOnce, hBad, guard, failure]

/-- (`LRC-61` / `03:W13`): an agreement that fails `setup` is rejected by `prepareRoute`. -/
theorem rejected_setup_no_prepare (a : Agreement) (h : Nat) (transport : Transport)
    (issue : SetupIssue) (hBad : setup a h = some issue) :
    prepareRoute a h transport = .error issue := by
  unfold prepareRoute
  split <;> simp_all

/-- (`LRC-61` / `03:W13`): no `PreparedRoute` can exist for an agreement that fails `setup`. -/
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

/-- (`LRC-60` / `03:W12`): `readField` is observationally invariant under padding-only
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

/-- (`LRC-60` / `03:W12`): `readInStore` is observationally invariant under padding-only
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

/-- In any reachable transmit history, `.initialized` arises only from a setup-validated
write of an `extent a h` grant whose retained partition is the layout partition: the header
span, the agreed layout's field bytes and padding, disjoint and covering every byte. -/
theorem reachable_initialized_from_write (p : Transport) (bs : Bytes) (part : Partition)
    (hr : TxReachable (.initialized p bs part)) :
    ∃ a h, setup a h = none ∧ layoutPartition a h = some part ∧ bs.length = extent a h ∧
      part.wire = List.range h ∧
      (part.wire ++ part.fields ++ part.padding).Nodup ∧
      (part.wire ++ part.fields ++ part.padding).mergeSort = List.range bs.length := by
  cases hr with
  | @step tx0 _ _ hstep =>
    cases hstep with
    | @init _ _ a h _ ok =>
      obtain ⟨_, part', hout, hSetup, hp, size⟩ := write_complete _ _ a h _ ok
      cases hout
      have spec := layout_partition_spec a h part hp
      exact ⟨a, h, hSetup, hp, size, spec.1, layout_partition_disjoint a h part hp,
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

/-- (`LRC-61` / `03:W13`): every `PreparedTxReachable` state is also `TxReachable`. -/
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

/-- (`LRC-61` / `03:W13`): in any prepared-route transmit history, `.granted` carries the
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

/-- (`LRC-61` / `03:W13`): in any prepared-route transmit history, `.initialized` carries
the route's fixed transport, exact layout partition, valid setup, exact extent length, and
a `ProducerWitness pr bs`. -/
theorem prepared_reachable_initialized_provenance (pr : PreparedRoute) (p : Transport)
    (bs : Bytes) (part : Partition)
    (hr : PreparedTxReachable pr (.initialized p bs part)) :
    p = pr.transport ∧ part = pr.partition ∧ setup pr.agreement pr.headerLen = none ∧
    bs.length = extent pr.agreement pr.headerLen ∧ ProducerWitness pr bs := by
  cases hr with
  | @step tx0 _ hPrev st =>
    cases st with
    | @init _ _ bs' witness ok =>
      obtain ⟨p', part', hout, hSetup, hp, hLen⟩ :=
        write_complete tx0 _ pr.agreement pr.headerLen bs' ok
      cases hout
      have hGrant : tx0 = .granted p (extent pr.agreement pr.headerLen) := by
        obtain ⟨p', _, ht, _, _, _, _, ho⟩ := (write_once_eq_some _ _ _ _ _).mp ok
        cases ho
        exact ht
      rw [hGrant] at hPrev
      have hFix := prepared_reachable_granted_fixed pr p (extent pr.agreement pr.headerLen) hPrev
      have hPartEq : part = pr.partition := by
        have hEq := hp.symm.trans pr.partOK
        exact Option.some.inj hEq
      exact ⟨hFix.1, hPartEq, hSetup, hLen, witness⟩
    | send ok =>
      have ⟨⟨_, _, hEq⟩, _⟩ := send_consumes _ _ ok
      cases hEq
    | cancel ok =>
      cases ‹Tx› <;> simp [abandon] at ok

/-- (`LRC-61` / `03:W13`): every sent state in a prepared-route transmit history consumes at
most one copy from a setup-validated route and a producer-witnessed payload of exact extent. -/
theorem prepared_reachable_sent_from_producer (pr : PreparedRoute) (k : Nat)
    (hr : PreparedTxReachable pr (.sent k)) :
    k ≤ 1 ∧ setup pr.agreement pr.headerLen = none ∧
    ∃ bs, ProducerWitness pr bs ∧ bs.length = extent pr.agreement pr.headerLen := by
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
        obtain ⟨_, _, hSetup, hLen, hWit⟩ :=
          prepared_reachable_initialized_provenance pr p bs part hPrev
        exact ⟨hCopies, hSetup, bs, hWit, hLen⟩
      | _ => simp [transmit] at ok
    | cancel ok =>
      cases ‹Tx› <;> simp [abandon] at ok

/-- `reachable_forwarding_aligned` (ODD-B-B09,
`req~wire-native-carrier-crossing-alignment-preserved~1`):
every send of a prepared protected forwarding route consumes at most one copy and lands at an
address aligned to both the transport alignment and the agreed native alignment `A`. -/
theorem reachable_forwarding_aligned (pr : PreparedRoute) (k addr align : Nat) (rf : Bool)
    (hT : pr.transport = .forwarding addr align rf) (hProt : pr.headerLen ≠ 0)
    (hr : PreparedTxReachable pr (.sent k)) :
    k ≤ 1 ∧ rf = true ∧ 0 < align ∧ addr % align = 0 ∧
      addr % pr.agreement.expected.alignment = 0 := by
  have hk := (prepared_reachable_sent_from_producer pr k hr).1
  have hf := pr.forwardOK
  rw [hT] at hf
  simp only [forwardingOK, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq,
    hProt, false_or] at hf
  exact ⟨hk, hf.1.1, hf.1.2.1, hf.1.2.2, hf.2⟩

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
`LRC-58`, `LRC-60`, `LRC-61`) -/

-- Stage 5 `req~wire-native-deadline-acceptance-events~4`: distinct nested waits vs enclosing op.
private def liveEnclosing : Wait := .bounded ⟨50, some 10⟩ (some ⟨200, some 100⟩)
private def expiredEnclosing : Wait := .bounded ⟨50, some 60⟩ (some ⟨200, some 100⟩)
#guard settleNested .pending liveEnclosing .expired == .failed
#guard settleNested .pending liveEnclosing .cancelled == .cancelled
#guard settleNested .pending liveEnclosing .success == .pending
#guard settleNested .pending expiredEnclosing .expired == .expired
#guard settleNested .cancelled liveEnclosing .success == .cancelled
#guard settleNested .expired liveEnclosing .expired == .expired

-- `LRC-60` / `03:W12`: padding-only differences never cause `readField` to fail.
private def padLayout : Layout := .field "val" 0 2 2 (.scalar .u16 1 2)
private def padIdent : Identity := ⟨"PadU16", 4, 2, padLayout, "le64", true⟩
private def padAgr : Agreement :=
  ⟨"r", padIdent, padIdent, 0xf0e2, none, 1, ⟨some 0xf0e2, []⟩,
    .direct ⟨some 2, 2, true, 2⟩, none⟩
private def padSrc : RawSource := ⟨"pub.example", 1, 1, 1, 0x8001⟩
private def padFrame (p0 p1 : Octet) : Frame :=
  ⟨⟨[11, 0, p0, p1], padSrc, none, 0xf0e2, true⟩, 64, 4, some ⟨padIdent, 1, none⟩, 7, 4, true⟩
private def padLoanA := (borrow .plain padAgr (padFrame 0x00 0x00) .idle).loan
private def padLoanB := (borrow .plain padAgr (padFrame 0xAA 0x55) .idle).loan
#guard padLoanA.isSome && padLoanB.isSome
#guard (padLoanA.bind fun (vA, _) => padLoanB.bind fun (_, lB) =>
  readField vA lB ["val"] 0) == some ⟨.u16, 11⟩
#guard (padLoanB.bind fun (vB, _) => padLoanA.bind fun (_, lA) =>
  readField vB lA ["val"] 0) == some ⟨.u16, 11⟩

-- `LRC-58` / `03:W10`: `borrow` threads response age (`created=10, ttl=9` at `wall=20, D=20`).
private def ageKey : RouteKey := ⟨.response, 1, none, .explicitNone⟩
private def ageSrc : RawSource := ⟨"srv.example", 1, 1, 1, 1⟩
private def agePlan : Plan := ⟨ageKey, [⟨"srv", ageSrc, ageKey, .unconfigured⟩], .unconfigured⟩
private def ageClient : Rpc.Client :=
  { tenure := ⟨1, 42, 0⟩, plan := agePlan, clientID := 1, sent := ⟨0, 1⟩, deadline := 20 }
private def ageFrame : Frame :=
  ⟨⟨List.replicate 52 0, ageSrc, none, 0xf0e2, true⟩, 64, 52, some ⟨padIdent, 1, none⟩, 1, 52, true⟩
private def agedAcq :=
  borrow (.reply ageClient ⟨1, 42, 0⟩) padAgr ageFrame
    (.bounded ⟨10, some 10⟩ (some ⟨20, some 20⟩)) (some 10) (some 9)
#guard agedAcq.loan.isNone
#guard match agedAcq.report.outcome with | .error .responseAge => true | _ => false
#guard agedAcq.report.client.map (·.call.openCall) == some true
#guard agedAcq.report.client.bind Rpc.Update.timeout == none

-- `LRC-61` / `03:W13`: a mismatched built layout fails both `prepareRoute` and `writeOnce`.
private def badBuiltIdent : Identity := {padIdent with size := 8}
private def badSetupAgr : Agreement := {padAgr with built := badBuiltIdent}
#guard (prepareRoute badSetupAgr 0 .zeroCopy).toOption.isNone
#guard (writeOnce (.granted .zeroCopy 4) badSetupAgr 0 [11, 0, 0, 0]).isNone
#guard (prepareRoute padAgr 0 .zeroCopy).toOption.isSome
#guard (writeOnce (.granted .zeroCopy 4) padAgr 0 [11, 0, 0, 0]).bind transmit == some (.sent 0)

-- PRECHECK B07/B08, ODD-B-B08: the arrival is judged before any copy; a copy-route image is
-- made only after the pre-copy admission and is never replaced by caller bytes.
private def u16Ident : Identity := ⟨"U16", 2, 2, .field "val" 0 2 2 (.scalar .u16 1 2), "le", true⟩
private def u16Agr (p : Path) : Agreement :=
  ⟨"r", u16Ident, u16Ident, 0xf0e2, none, 1, ⟨some 0xf0e2, []⟩, p, none⟩
private def copyA : Agreement := u16Agr (.copy 1024 64 true true)
private def directA : Agreement := u16Agr (.direct ⟨some 2, 2, true, 2⟩)
private def u16Frame (bs : Bytes) (gen : Nat := 7) (w : Option Writer := some ⟨u16Ident, 1, none⟩) :
    Frame :=
  ⟨⟨bs, padSrc, none, 0xf0e2, true⟩, 64, 64, w, gen, bs.length, true⟩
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

-- ODD-B-B09: a protected `A = 2` route refuses forwarding address 1 even under transport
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

end UPProtocol.Wires.Native
