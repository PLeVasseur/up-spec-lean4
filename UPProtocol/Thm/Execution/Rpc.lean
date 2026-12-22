import UPProtocol.Spec.Execution.Rpc
import UPProtocol.Thm.Basics.Status

/-!
# Caller decisions, registrations and per-owner conservation

## Main theorems
`terminal_trace` proves decision stability. `strict_past_deadline_always_expires` proves first-event
expiry over EVERY action (including abandonment and handle loss). `owner_once` counts
actual releases by identity. `cumulative_cleanup` spans arbitrarily many disjoint opportunities.
The boundary traces exercise admission, expiry diagnostics and forgotten handles.

## up-spec References
* up-l2/api.adoc:514-536,722-760,774-960 (`req~rpc-request-gate-order~1`,
  `req~rpc-tie-first~1`, `req~rpc-client-prewire-branches~1`, `req~rpc-client-permitted-absence~1`,
  `dsn~communication-layer-rpc-client-terminal-event~2`,
  `dsn~communication-layer-rpc-client-advisory-keeps-pending~1`,
  `dsn~communication-layer-rpc-client-timeout-deadline-exceeded~2`)
* basics/error_model.adoc:228-309
  (`dsn~service-error-model-failed-rpc~3`, `dsn~service-error-model-failed-rpc-status~2`)
* basics/uattributes.adoc:342-351,807-959 (`dsn~up-attributes-ttl-timeout~3`,
  `dsn~up-attributes-client-response-match~2`)
* up-l1/utransport.adoc:519-521,651-653,885-887 (`dsn~utransport-send-handed-over~1`,
  `dsn~utransport-receive-unexpired~1`)
* up-l2/rpc-response-admission.adoc:58-63,136-160
  (`req~rpc-ttl-order~1`, `req~rpc-rejection-once~1`, `req~rpc-refusal-cause~1`)
* up-l1/wires/e2e-profile-v1/common-header-and-crc.adoc:113-124,319-321,977-980,1043-1045
  (`req~wire-e2e-common-serialized-coverage~1`,
  `req~wire-e2e-common-response-result-value~1`, `req~wire-e2e-common-corrupt-response-tuples~1`)
* up-l1/wires/e2e/frame-checks-and-refusals.adoc:217-219,403-406,612-614
  (`req~wire-e2e-identity-mismatch-refused~1`, `req~wire-e2e-undeclared-before-mismatch~1`,
  `req~wire-e2e-refusal-named~1`)
* up-l1/wires/e2e-profile-v1/sender-membership.adoc:899-913
  (`req~wire-e2e-data-id-membership-established~2`)
* up-l1/wires/e2e-profile-v1/refusals-and-responses.adoc:773-781,891-911,949-951,
  1071-1073,1123-1140,1268-1272
  (`req~wire-e2e-client-response-status-agreement~3`, `req~wire-e2e-client-mismatch-last-refusal~1`,
  `req~wire-e2e-data-id-undeclared-source-response-refused-last-refusal-recorded~2`,
  `req~wire-e2e-data-id-undeclared-source-timeout-names-advisory-refusal~3`,
  `req~wire-e2e-data-id-undeclared-source-timeout-names-last-refusal~3`)
* up-l2/execution/notifications-abandonment-and-timers.adoc:590-644,790-818
  (`req~sdk-owned-frame-async-kept-forgotten-capacity-charged~1`,
  `req~sdk-owned-frame-async-kept-forgotten-slot-not-reused~1`)
-/

namespace UPProtocol.Execution.Rpc

/-- Any prepared request preserves the body and has a valid rounded TTL and two endpoints. -/
theorem prepared (id now : Nat) (i : Invocation) (r : Request)
    (ok : prepare id now i = .ok r) :
    0 < r.ttl ∧ r.ttl ≤ 0xffffffff ∧ r.payload = i.payload ∧
    r.method.method = true ∧ r.source.reply = true ∧ r.priority.isRpcEligible = true := by
  simp [prepare] at ok
  split at ok <;> simp_all
  grind

/-- A nonpositive duration is refused independently of the other options. -/
theorem nonpositive (id t : Nat) (i : Invocation) (h : i.micros ≤ 0) :
    prepare id t i = .error .invalidArgument := by
  have he : i.micros.toNat = 0 := by omega
  simp [prepare, he]

/-- Every provider success has a fresh response id, correlation and present result. A fieldless
result is the registered codec's `encodeEmpty`. -/
theorem provider_result (c : UPProtocol.Basics.StatusCodec) (r : Request) (k : ResultType)
    (b : Bytes) :
    ∃ a, answer c r k (.success b) = some a ∧ a.id ≠ r.id ∧ a.reqid = r.id ∧
      a.source = r.method ∧ a.sink = r.source ∧ a.ttl = r.ttl ∧ a.priority = r.priority ∧
      a.body = some (if k == .empty then c.encodeEmpty else b) := by
  simp [answer]
  omega

/-- The selected codec, not a fixed length, governs a fieldless success: its body is exactly
`c.encodeEmpty` whatever bytes the handler supplied. A record success keeps the handler bytes, so
a contracted zero-length payload is present (`some []`) and distinct from absence. -/
theorem fieldless_body_from_codec (c : UPProtocol.Basics.StatusCodec) (r : Request) (b : Bytes) :
    (answer c r .empty (.success b)).map Response.body = some (some c.encodeEmpty) ∧
    (answer c r .record (.success b)).map Response.body = some (some b) ∧
    (answer c r .record (.success [])).map Response.body = some (some []) :=
  ⟨rfl, rfl, rfl⟩

/-- Checked provider diagnostics agree with the error code and survive consumer extraction under
every lawful registered status codec. -/
theorem diagnostics (c : UPProtocol.Basics.StatusCodec) (hc : c.Lawful) (r : Request)
    (k : ResultType) (d : Status) (bad : d.code ≠ .ok)
    (bs : Bytes) (written : d.write? c = some bs) :
    (answer c r k (.failure d true)).map consume =
      some ⟨RawCode.ofUCode d.code, some bs, some d.toReceived, none, none, none⟩ ∧
    c.read? bs = some d.toReceived.toBasics := by
  have hnz : RawCode.ofUCode d.code ≠ 0 := by
    cases h : d.code <;> simp [h] at bad <;> decide
  refine ⟨?_, UPProtocol.Basics.StatusCodec.write?_sound c hc _ _ written⟩
  simp [answer, bad, written, consume, hnz, Status.toReceived]

/-- Received signed statuses always retain their raw representation, even outside writer
policy: the projection to the wire-agnostic `UPProtocol.Basics.UStatus` is lossless. -/
theorem received_status_raw (s : ReceivedStatus) : ReceivedStatus.ofBasics s.toBasics = s := by
  cases s; rfl

/-- A detail the registered codec cannot represent prevents diagnostic production, but never
changes the raw receive path. -/
theorem malformed_diagnostic_rejected (c : UPProtocol.Basics.StatusCodec) (r : Request)
    (k : ResultType)
    (hrep : c.representable ⟨RawCode.ofUCode .internal, none, [[0]]⟩ = false) :
    answer c r k (.failure { code := .internal, details := [[0]] } true) = none ∧
    ReceivedStatus.ofBasics (ReceivedStatus.toBasics { code := -1, details := [[0]] }) =
      { code := -1, details := [[0]] } := by
  refine ⟨?_, rfl⟩
  simp [answer, Status.write?, UPProtocol.Basics.StatusCodec.write?, Status.toReceived,
    ReceivedStatus.toBasics, hrep]

/-- With no registered status codec, a handler cannot attach a diagnostic detail. -/
theorem unsupported_diagnostic_refused (r : Request) (k : ResultType) (d : Status) :
    answer .unsupported r k (.failure d true) = none := by
  by_cases h : d.code = .ok
  · simp [answer, h]
  · simp [answer, h, Status.write?, UPProtocol.Basics.StatusCodec.write?,
      UPProtocol.Basics.StatusCodec.unsupported]

/-- Absent commstatus is normalized to OK (`0`), retaining optional bytes. -/
theorem absent_status (a : Response) (h : a.code = none) :
    consume a = ⟨0, a.body, none, none, none, none⟩ := by simp [consume, h]

/-- Timely correlated and admitted terminal responses complete an active submitted request. -/
theorem timely (s : Slot) (r : Request) (a : Arrival)
    (live : s.outcome = none) (req : s.request = some r) (tie : s.now ≤ r.start + r.ttl)
    (admitted : classify s r a = some .terminal) :
    (progress s r (some a)).outcome = some (.delivered (consume a.packet.response)) := by
  simp [progress, live, req, Nat.not_lt.mpr tie, admitted, finish]

/-- Decoded non-OK diagnostics survive any legal wire field order, including unknown codes. -/
theorem decoded_error (a : Response) (d : ReceivedStatus) (b : Bytes) (parsed : a.parsed = some d)
    (body : a.body = some b) (code : a.code = some d.code) (bad : d.code ≠ 0) :
    consume a = ⟨d.code, some b, some d, none, none, none⟩ := by
  have hbeq : (d.code == 0) = false := beq_false_of_ne bad
  simp [consume, parsed, body, code, hbeq]

@[simp] theorem wakeRetired_outcome (b a : Slot) : (wakeRetired b a).outcome = a.outcome := by
  unfold wakeRetired; split <;> (try split) <;> rfl

@[simp] theorem wakeRetired_sent (b a : Slot) : (wakeRetired b a).sent = a.sent := by
  unfold wakeRetired; split <;> (try split) <;> rfl

@[simp] theorem wakeRetired_reg (b a : Slot) : (wakeRetired b a).reg = a.reg := by
  unfold wakeRetired; split <;> (try split) <;> rfl

@[simp] theorem wakeRetired_request (b a : Slot) : (wakeRetired b a).request = a.request := by
  unfold wakeRetired; split <;> (try split) <;> rfl

@[simp] theorem wakeRetired_tenure (b a : Slot) : (wakeRetired b a).tenure = a.tenure := by
  unfold wakeRetired; split <;> (try split) <;> rfl

@[simp] theorem wakeRetired_owned (b a : Slot) : (wakeRetired b a).owned = a.owned := by
  unfold wakeRetired; split <;> (try split) <;> rfl

@[simp] theorem wakeRetired_released (b a : Slot) : (wakeRetired b a).released = a.released := by
  unfold wakeRetired; split <;> (try split) <;> rfl

private theorem recheck_time (s : Slot) : (recheck s).now = s.now := by
  unfold recheck
  split <;> first | rfl | split <;> rfl

private theorem retired_outcome (s : Slot) (e : End) (a : Action) :
    (retired s e a).outcome = s.outcome := by
  unfold retired
  split
  · rfl
  · cases e <;> cases a <;> simp [release, forgetHandle] <;> split <;> rfl

/-- Strictly past logical deadline `D = r.start + r.ttl`, EVERY action on a pending
tenure — including `.abandon`, `.lose`, `.poll`, `.fire`, and `.response` — commits
`DeadlineExceeded` first; handle disposal cannot override logical expiry. -/
theorem strict_past_deadline_always_expires (s : Slot) (r : Request) (t : Nat) (a : Action)
    (pending : s.outcome = none) (req : s.request = some r) (clock : s.now ≤ t)
    (late : r.start + r.ttl < t) :
    (drive s s.tenure t a).outcome =
      some (.delivered (expiry s)) := by
  have hnotlt : ¬ t < s.now := Nat.not_lt.mpr clock
  have hclose : (closeIfExpired s t).outcome =
      some (.delivered (expiry s)) := by
    simp [closeIfExpired, pending, req, late, finish]
  simp only [drive, bne_self_eq_false, Bool.false_or, decide_eq_true_eq, hnotlt, ↓reduceIte]
  rw [hclose]
  simpa [hclose] using
    retired_outcome (closeIfExpired s t) (.delivered (expiry s)) a

/-- Backward-compatible alias: all deciding progress paths share timeout priority. -/
theorem next_progress_timeout (s : Slot) (r : Request) (t : Nat) (a : Action)
    (pending : s.outcome = none) (req : s.request = some r) (clock : s.now ≤ t)
    (late : r.start + r.ttl < t) :
    (drive s s.tenure t a).outcome =
      some (.delivered (expiry s)) :=
  strict_past_deadline_always_expires s r t a pending req clock late

/-- Both public wait paths, including any replacement, have a live callback and timer
whenever they return pending. The same step consumes any pre-existing ready event. -/
theorem pending_covered (s : Slot) (r : Request) (t target : Nat)
    (live : s.outcome = none) (req : s.request = some r) (clock : s.now ≤ t)
    (held : s.forgotten = false) (a : Action) (wait : a = .poll ∨ a = .register target)
    (pending : (drive s s.tenure t a).outcome = none) :
    ∃ g, (drive s s.tenure t a).reg = some g ∧ g.armed = true ∧ g.serial = s.serial + 1 ∧
      (s.ready = true → (drive s s.tenure t a).wakes = s.wakes ++ [g.target]) := by
  have hnotexp : ¬ r.start + r.ttl < t := by
    intro hlate
    have hexp := strict_past_deadline_always_expires s r t a live req clock hlate
    rw [hexp] at pending
    cases pending
  rcases wait with rfl | rfl <;> cases ready : s.ready <;>
    simp [drive, closeIfExpired, live, req, Nat.not_lt.mpr clock, hnotexp, active, activeCore,
      Action.async, waitStep, recheck, ready, progress, held,
      Nat.max_eq_right clock] at pending ⊢ <;> grind

/-- Stale tenures cannot wake or complete a reused slot. -/
theorem stale_inert (s : Slot) (n t : Nat) (a : Action) (stale : n ≠ s.tenure) :
    drive s n t a = s := by simp [drive, stale]

/-- Neither an old response nor a regressing timer can move the clock backwards. -/
theorem old_sample (s : Slot) (n t : Nat) (a : Action) (old : t < s.now) :
    drive s n t a = s := by simp [drive, old]

/-- Terminal events may observe or clean up, never alter the accepted outcome. -/
theorem terminal (s : Slot) (n t : Nat) (a : Action) (e : End) (h : s.outcome = some e) :
    (drive s n t a).outcome = some e := by
  unfold drive
  split
  · exact h
  · simp only [closeIfExpired, h]
    simpa [h] using retired_outcome { s with now := max s.now t } e a

/-- Finite extensions cannot report a different result after a terminal decision. -/
theorem terminal_trace (s : Slot) (e : End) (h : s.outcome = some e)
    (es : List (Nat × Nat × Action)) :
    (es.foldl (fun x a => drive x a.1 a.2.1 a.2.2) s).outcome = some e := by
  induction es generalizing s with
  | nil => exact h
  | cons a _ ih => exact ih _ (terminal _ _ _ _ e h)

/-- A failed handoff ends the call locally and cannot be overwritten by a timer or response. -/
theorem failed_send (s : Slot) (r : Request) (code : UCode) (bad : code ≠ .ok)
    (first : s.sent = false) (live : s.now ≤ r.start + r.ttl)
    (es : List (Nat × Nat × Action)) :
    let t := active s r (.submit code)
    t.sent = false ∧ (es.foldl (fun x a => drive x a.1 a.2.1 a.2.2) t).outcome =
      some (.delivered (Delivery.ofUCode code)) := by
  constructor
  · simp [active, activeCore, Action.async, first, Nat.not_lt.mpr live, bad, finish]
  · apply terminal_trace
    simp [active, activeCore, Action.async, first, Nat.not_lt.mpr live, bad, finish]

/-- Registration rechecks an event latched before the callback was installed. -/
theorem no_lost_wake (s : Slot) (r : Request) (id : Nat) (event : s.ready = true)
    (held : s.forgotten = false) :
    (active s r (.register id)).wakes = s.wakes ++ [id] := by
  simp [active, activeCore, Action.async, waitStep, recheck, event, progress, held]
  repeat' first | rfl | split

/-- A replaced timer cannot advance the current operation. -/
theorem old_timer (s : Slot) (r : Request) (g : Registration) (n : Nat)
    (current : s.reg = some g) (stale : n ≠ g.serial) :
    active s r (.fire n) = s := by
  simp [active, activeCore, Action.async, current, Ne.symm stale, wakeRetired]

/-- Arming or replacing one registration cannot displace the other slot. -/
theorem isolation (m : System) (i : Bool) (n : Nat) (a : Action) :
    (act m i n a).slots (!i) = m.slots (!i) := by
  cases i <;> unfold act <;> split <;> rfl

/-- The cleanup transition partitions each identity's multiplicity exactly. -/
theorem release_balance (s : Slot) (p : Pass) (o : Owner) :
    (release s p).owned.count o + (release s p).released.count o =
      s.owned.count o + s.released.count o := by
  simp only [release, clean, List.count_append]
  cases e : p.canFree o
  · rw [List.count_filter (by simp [e])]
    have no : (s.owned.filter p.canFree).count o = 0 := by simp [List.count_eq_zero, e]
    omega
  · have no : (s.owned.filter (fun x => !p.canFree x)).count o = 0 := by
      simp [List.count_eq_zero, e]
    rw [List.count_filter e]
    omega

/-- From one charge per identity every cleanup prefix leaves it held or released once. -/
theorem owner_once (s : Slot) (ps : List Pass) (o : Owner)
    (start : s.owned.count o + s.released.count o = 1) :
    let t := ps.foldl release s
    t.owned.count o + t.released.count o = 1 := by
  induction ps generalizing s with
  | nil => exact start
  | cons p _ ih => exact ih _ ((release_balance s p o).trans start)

/-- An owner remains charged exactly while every pass has lacked eligibility. -/
theorem cumulative_cleanup (s : Slot) (ps : List Pass) (o : Owner) :
    o ∈ (ps.foldl release s).owned ↔ o ∈ s.owned ∧ ∀ p ∈ ps, p.canFree o = false := by
  induction ps generalizing s with
  | nil => simp
  | cons p ps ih =>
    rw [List.foldl_cons, ih]
    simp [release, clean, and_assoc]

/-- If each owner can complete on some pass, the entire tenure drains. -/
theorem drain (s : Slot) (ps : List Pass) (ready : ∀ o ∈ s.owned, ∃ p ∈ ps, p.canFree o) :
    (ps.foldl release s).owned = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro o h
  obtain ⟨mem, blocked⟩ := (cumulative_cleanup s ps o).mp h
  obtain ⟨p, hp, ok⟩ := ready o mem
  exact Bool.noConfusion (ok.symm.trans (blocked p hp))

/-- Abandonment never retracts traffic or changes recorded peer dispatch. -/
theorem peer_effects (m : System) (i : Bool) (n : Nat) (p : Pass) :
    (act m i n (.abandon p)).traffic = m.traffic ∧
    (act m i n (.abandon p)).dispatched = m.dispatched := by
  simp only [act, bindAction]
  cases h : m.slots i with
  | none => exact ⟨rfl, rfl⟩
  | some s =>
    have same : (drive s n m.now (.abandon p)).sent = s.sent := by
      unfold drive
      split
      · rfl
      · cases ho : s.outcome with
        | some e =>
          simp only [closeIfExpired, ho]
          cases e <;> simp only [retired] <;> split <;> rfl
        | none =>
          cases hr : s.request with
          | none => simp [closeIfExpired, ho, hr]
          | some r =>
            by_cases hexp : m.now > r.start + r.ttl
            · simp [closeIfExpired, ho, hr, hexp, finish, retired, release] <;> split <;> simp
            · simp [closeIfExpired, ho, hr, hexp, active, activeCore, Action.async, finish,
                release] <;> split <;> rfl
    simp [put, same]

/-- Both successful and rejected calls begin with one charge per owner, never two. -/
theorem fresh_owner_once (n id now : Nat) (i : Invocation) (ps : List Pass) (o : Owner) :
    let t := ps.foldl release (beginCall n id now i)
    t.owned.count o + t.released.count o = 1 := by
  apply owner_once
  unfold beginCall
  split <;> cases o <;> rfl

/-- An abandoned tenure can release only once per owner across actual runtime events. -/
theorem abandoned_once (s : Slot) (o : Owner) (ended : s.outcome = some .abandoned)
    (charge : s.owned.count o + s.released.count o = 1)
    (events : List (Nat × Nat × Action)) :
    let t := events.foldl (fun x a => drive x a.1 a.2.1 a.2.2) s
    t.owned.count o + t.released.count o = 1 := by
  induction events generalizing s with
  | nil => exact charge
  | cons a _ ih =>
    apply ih _ (terminal _ _ _ _ _ ended)
    unfold drive
    split
    · exact charge
    · simp only [closeIfExpired, ended]
      unfold retired
      split
      · exact charge
      · cases a.2.2 <;> first | exact charge | exact (release_balance _ _ _).trans charge

/-- A rejected invocation has no submission edge, even if explicitly handed a send event. -/
theorem invalid_no_send (n id now : Nat) (i : Invocation)
    (bad : prepare id now i = .error .invalidArgument) :
    let s := beginCall n id now i
    (drive s n now (.submit .ok)).sent = false ∧ s.request = none := by
  simp [beginCall, bad, drive, closeIfExpired, retired]

/-- Explicit abandonment before submission leaves neither a pending call nor an outgoing send. -/
theorem pre_submit (s : Slot) (r : Request) (p : Pass) (unsent : s.sent = false)
    (held : s.forgotten = false) :
    let t := active s r (.abandon p)
    t.outcome = some .abandoned ∧ t.sent = false ∧ t.reg = none := by
  simp [active, activeCore, Action.async, finish, release, unsent, held]

/-- Timer delivery is an interface equation for ordinary progress on the same request. -/
theorem timer_progress (s : Slot) (r : Request) (g : Registration)
    (current : s.reg = some g) (armed : g.armed = true)
    (held : s.forgotten = false) :
    (active s r (.fire g.serial)).outcome = (active s r .poll).outcome := by
  cases ready : s.ready <;>
    simp [active, activeCore, Action.async, current, armed, waitStep, progress, recheck,
      ready, held] <;> repeat' first | rfl | split

/-- Successive cleanup events in the current tenure use the real retirement guard. -/
theorem drive_drain (s : Slot) (d : Delivery) (ps : List Pass)
    (accepted : s.outcome = some (.delivered d)) (disposed : s.dropped = true)
    (kept : s.forgotten = false)
    (ready : ∀ o ∈ s.owned, ∃ p ∈ ps, p.canFree o) :
    (ps.foldl (fun x p => drive x x.tenure x.now (.cleanup p)) s).owned = [] := by
  have eq : ps.foldl (fun x p => drive x x.tenure x.now (.cleanup p)) s =
      ps.foldl release s := by
    clear ready
    induction ps generalizing s with
    | nil => rfl
    | cons p _ ih =>
      have step : drive s s.tenure s.now (.cleanup p) = release s p := by
        simp [drive, closeIfExpired, accepted, retired, disposed, release, kept]
      rw [List.foldl_cons, step, List.foldl_cons]
      exact ih _ accepted disposed kept
  rw [eq]
  exact drain s ps ready

/-- Dropping a committed but unread value makes observation impossible and enables cleanup. -/
theorem drop_committed (s : Slot) (d : Delivery) (p : Pass)
    (accepted : s.outcome = some (.delivered d)) (unread : s.observed = none)
    (held : s.forgotten = false) :
    let t := drive s s.tenure s.now (.abandon p)
    t.dropped = true ∧ t.outcome = s.outcome ∧ t.owned = clean s.owned p ∧
      (drive t t.tenure t.now .observe).observed = none := by
  simp [drive, closeIfExpired, accepted, retired, release, unread, held]

/-- A submitted, correlated arrival wakes the installed target on this step. -/
theorem response_wakes (s : Slot) (r : Request) (a : Arrival) (g : Registration)
    (matchId : tied s r a) (installed : s.reg = some g) :
    (active s r (.response a)).wakes = s.wakes ++ [g.target] := by
  simp only [active, Action.async, ↓reduceIte]
  have core : (activeCore s r (.response a)).wakes = s.wakes ++ [g.target] := by
    simp [activeCore, progress, recheck, matchId, installed, finish]
    repeat' first | rfl | split
  unfold wakeRetired
  rw [installed]
  simp only []
  split
  · rename_i h
    simp [core] at h
  · exact core

/-- A drop on a committed result is irreversible even through arbitrary later events. -/
theorem disposed_trace (s : Slot) (d : Delivery) (accepted : s.outcome = some (.delivered d))
    (gone : s.dropped) (unread : s.observed = none) (es : List (Nat × Nat × Action)) :
    let t := es.foldl (fun x a => drive x a.1 a.2.1 a.2.2) s
    t.observed = none ∧ t.dropped := by
  induction es generalizing s with
  | nil => exact ⟨unread, gone⟩
  | cons a _ ih =>
    apply ih _ (terminal _ _ _ _ _ accepted)
    all_goals
      unfold drive
      split
      · assumption
      · cases h : s.forgotten <;> cases a.2.2 <;>
          simp [closeIfExpired, accepted, retired, h, gone, unread, release]

/-- Every post-acceptance release path conserves the original per-owner charge. -/
theorem delivered_balance (s : Slot) (d : Delivery) (o : Owner)
    (ended : s.outcome = some (.delivered d)) (events : List (Nat × Nat × Action)) :
    let t := events.foldl (fun x a => drive x a.1 a.2.1 a.2.2) s
    t.owned.count o + t.released.count o = s.owned.count o + s.released.count o := by
  induction events generalizing s with
  | nil => rfl
  | cons a _ ih =>
    dsimp only [List.foldl_cons]
    rw [ih _ (terminal _ _ _ _ _ ended)]
    unfold drive
    split
    · rfl
    · simp only [closeIfExpired, ended]
      unfold retired
      split
      · rfl
      cases a.2.2 <;> simp only <;>
        first
        | rfl
        | exact release_balance _ _ o
        | split <;> first | rfl | exact release_balance _ _ o

private theorem progress_wakes (s : Slot) (r : Request) (a : Option Arrival) :
    (progress s r a).wakes = s.wakes := by
  unfold progress
  repeat' first | rfl | split

private theorem recheck_wakes (s : Slot) : s.wakes.length ≤ (recheck s).wakes.length := by
  unfold recheck
  split
  · exact Nat.le_refl _
  · split <;> simp

private theorem recheck_wakes' (t : Slot) (w : List Nat) (h : t.wakes = w) :
    w.length ≤ (recheck t).wakes.length := h ▸ recheck_wakes t

private theorem core_wakes (s : Slot) (r : Request) (a : Action) :
    s.wakes.length ≤ (activeCore s r a).wakes.length := by
  cases a <;> simp only [activeCore, waitStep, release, finish]
  all_goals (repeat' split)
  all_goals (try rw [progress_wakes])
  all_goals first | exact Nat.le_refl _ | exact recheck_wakes' _ _ rfl

/-- Every asynchronous terminal edge wakes the registered waiter in that same step:
whatever runtime event (submit failure, response, notification, timer, peer death, clock failure)
retires a registration, the waiter's own target is among the wakes delivered by that step. -/
theorem async_terminal_wakes (s : Slot) (r : Request) (a : Action) (g : Registration)
    (async : a.async = true) (installed : s.reg = some g) (retired : (active s r a).reg = none) :
    g.target ∈ (active s r a).wakes.drop s.wakes.length := by
  simp only [active, async, ↓reduceIte] at retired ⊢
  rw [wakeRetired_reg] at retired
  have ge := core_wakes s r a
  unfold wakeRetired
  rw [installed]
  simp only [retired, Option.isNone_none, Bool.true_and]
  split
  · rename_i h
    rw [List.drop_append_of_le_length ge]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  · rename_i h
    simpa using h

/-! ## Admission and checked-use invariants -/

/-- A checked URI cannot have a zero instance, even at an otherwise valid host. -/
theorem checked_uri_rejects_zero (host : String) (service resource : UInt16) (major : UInt8) :
    UPProtocol.Execution.Uri.checked host service 0 major resource = none := by
  simp [Uri.checked, Uri.valid]

/-- The correlation key is independent of the response's own TTL and priority. -/
theorem correlation_fields (r : Request) (a : Response) :
    correlated r a ↔ a.reqid = r.id ∧ a.source = r.method ∧ a.sink = r.source := by
  simp [correlated, and_assoc]

/-- A positive TTL requires a real creation time and a successful, unexpired wall sample. -/
theorem positive_age (c : ResponseCopy) (pos : c.response.ttl ≠ 0) :
    c.fresh ↔ ∃ created wall, c.createdAt = some created ∧ c.ageRead = some wall ∧
      wall ≤ created + c.response.ttl := by
  cases hc : c.createdAt <;> cases hw : c.ageRead <;> simp [ResponseCopy.fresh, pos, hc, hw]

/-- A zero response TTL suppresses both lookups, independently of the caller deadline. -/
theorem zero_age (c : ResponseCopy) (zero : c.response.ttl = 0) : c.fresh = true := by
  simp [ResponseCopy.fresh, zero]

/-- Every accepted class, including advisory, has the current call, copy and age evidence. -/
theorem admitted_binding (s : Slot) (r : Request) (x : Arrival) (v : ArrivalClass)
    (accepted : classify s r x = some v) (good : ∀ why, v ≠ .refused why) :
    s.outcome = none ∧ s.sent ∧ s.request = some r ∧ x.evidence.request = r ∧
    x.evidence.tenure = s.tenure ∧ x.evidence.sample = s.now ∧ x.evidence.checked = x.packet ∧
    correlatedIn s r x.packet.response ∧ x.evidence.gates.envelope ∧ x.evidence.gates.metadata ∧
    x.evidence.gates.peer ∧
    (r.protectedRoute → x.packet.response.source.host.isEmpty → x.evidence.gates.member) ∧
    x.packet.fresh ∧
    wireClass r x.packet x.evidence.wire = v := by
  unfold classify at accepted
  split at accepted
  · contradiction
  · rename_i bound
    simp [tied] at bound
    split at accepted
    · exact False.elim (good _ (Option.some.inj accepted.symm))
    · split at accepted
      · exact False.elim (good _ (Option.some.inj accepted.symm))
      · simp_all

/-- On plain routes only nonzero status, permitted absence or checked present bytes pass. -/
theorem plain_terminal_iff (r : Request) (c : ResponseCopy) (w : ResponseWire)
    (plain : r.protectedRoute = false) :
    wireClass r c w = .terminal ↔ c.response.code.getD 0 ≠ 0 ∨
      (c.outer = .absent ∧ c.response.body = none ∧ r.allowAbsentPayload) ∨
      (c.outer = .plain ∧ c.response.body.isSome ∧ w = .plainChecked) := by
  cases h : c.response.body <;> cases w <;> simp [wireClass, plain, h] <;> grind

/-- A protected ordinary result needs header verification and exact numerical agreement.
An absent successful body additionally needs the operation's permission. -/
theorem protected_terminal (r : Request) (c : ResponseCopy) (w : ResponseWire)
    (prot : r.protectedRoute = true) (ok : wireClass r c w = .terminal) :
    c.outer = .header ∧
    (∃ st, w = .ordinary st ∧ c.response.code.getD 0 = RawCode.ofUCode st) ∧
    (c.response.code.getD 0 = 0 → c.response.body = none → r.allowAbsentPayload) := by
  cases w <;> simp [wireClass, prot] at ok ⊢ <;> grind

/-- Final and advisory refusals are disjoint from ordinary Aborted, and require status 10
and a defined kind on the actual protected copy. -/
theorem refusal_agreement (r : Request) (c : ResponseCopy) (w : ResponseWire) (k : Nat)
    (h : wireClass r c w = .finalRefusal k ∨ wireClass r c w = .advisory k) :
    r.protectedRoute ∧ c.outer = .header ∧ c.response.code.getD 0 = RawCode.ofUCode .aborted ∧
    1 ≤ k ∧ k ≤ 7 ∧ (w = .final .aborted k ∨ w = .advisory .aborted k) := by
  cases w <;> simp [wireClass, validRefusal] at h ⊢ <;> grind

/-- Progress on time can commit only a checked terminal class with the actual outer code. -/
theorem committed_response (s : Slot) (r : Request) (x : Arrival) (d : Delivery)
    (pending : s.outcome = none) (live : s.now ≤ r.start + r.ttl)
    (done : (progress s r (some x)).outcome = some (.delivered d)) :
    (classify s r x = some .terminal ∨ ∃ k, classify s r x = some (.finalRefusal k)) ∧
    d.code = x.packet.response.code.getD 0 := by
  by_cases req : s.request = some r
  · simp [progress, pending, req, Nat.not_lt.mpr live] at done
    split at done <;> simp [finish, pending] at done
    · cases done
      simp_all
    · cases done
      simp_all [consume]
      split <;> simp_all
  · simp [progress, pending, req] at done

/-- Admission at the server binds the whole request and exactly its receipt time. -/
theorem server_ordered (r : Request) (t : Nat) (e : RequestReceipt)
    (passed : requestFailure r t e = none) :
    e.request = r ∧ e.receivedAt = t ∧ e.gates.envelope ∧ e.gates.metadata ∧
    e.gates.peer ∧
    (r.protectedRoute → (r.source.host.isEmpty || r.method.host.isEmpty) → e.gates.member) ∧
    0 < r.ttl ∧ r.start ≤ t ∧ t ≤ r.start + r.ttl ∧
    (r.protectedRoute → e.outer = .header ∧ e.preflight ∧ e.wire = .verified) ∧
    (r.payload.isSome → e.preflight ∧ e.decoded) ∧
    (r.protectedRoute = false → r.payload = none → e.outer = .absent ∧ e.allowAbsent) := by
  unfold requestFailure at passed
  repeat' split at passed <;> try contradiction
  all_goals simp_all <;> grind

/-- Even a hand-constructed queue cannot dispatch evidence for a different request. -/
theorem dispatch_requires_receipt (m : System) (id : Nat) (r : Request) (kind : ResultType)
    (idle : m.handler = none) (sent : (dispatch m id).handler = some (r, kind)) :
    ∃ e ∈ m.received, e.request = r ∧ e.receivedAt ≤ m.now ∧
      requestFailure r e.receivedAt e = none := by
  simp [dispatch, idle] at sent
  split at sent
  · rename_i u k q e _ _ found
    split at sent
    · rename_i ok
      simp at sent ok
      obtain ⟨rfl, rfl⟩ := sent
      exact ⟨e, List.mem_of_find?_eq_some found, (server_ordered _ _ _ ok.2).1,
        ok.1.2, ok.2⟩
    · simp [refuse, idle] at sent
  · simp [refuse, idle] at sent

/-- Local reply evidence can never verify a refusal answer. A verified ordinary status
is exactly the one emitted by the handler. -/
theorem handler_reply_binding (q : HandlerReply) (w : ResponseWire) (st : UCode) (k : Nat) :
    q.bindWire w ≠ .final st k ∧ q.bindWire w ≠ .advisory st k ∧
    (q.bindWire w = .ordinary st → w = .ordinary st ∧ st = q.status) := by
  cases w <;> simp [HandlerReply.bindWire] <;> grind

/-- Replaying a processed serial cannot reach any gate again, even with changed evidence. -/
theorem processed_copy_inert (s : Slot) (r : Request) (x : Arrival)
    (used : x.packet.serial ∈ s.processed.map Prod.fst) :
    tied s r x = false ∧ classify s r x = none ∧
    (progress s r (some x)).processed = s.processed := by
  have hit : s.processed.any (·.1 == x.packet.serial) = true := by
    simpa [List.any_eq_true] using (List.mem_map.mp used)
  have untied : tied s r x = false := by simp [tied, hit]
  have skip : classify s r x = none := by simp [classify, untied]
  refine ⟨untied, skip, ?_⟩
  simp only [progress, skip]
  repeat' first | rfl | split

/-- No progress step can duplicate a serial in the per-tenure accounting history. -/
theorem progress_unique_copies (s : Slot) (r : Request) (a : Option Arrival)
    (unique : (s.processed.map Prod.fst).Nodup) :
    ((progress s r a).processed.map Prod.fst).Nodup := by
  cases a with
  | none =>
    unfold progress
    repeat' first | exact unique | split
  | some x =>
    by_cases used : x.packet.serial ∈ s.processed.map Prod.fst
    · rw [(processed_copy_inert s r x used).2.2]
      exact unique
    · simp only [progress]
      repeat' first | exact unique | split
      all_goals exact List.nodup_cons.mpr ⟨used, unique⟩

private theorem wake_processed (a b : Slot) :
    (wakeRetired a b).processed = b.processed := by
  unfold wakeRetired
  repeat' first | rfl | split

private theorem recheck_processed (s : Slot) : (recheck s).processed = s.processed := by
  unfold recheck
  repeat' first | rfl | split

private theorem active_unique (s : Slot) (r : Request) (a : Action)
    (unique : (s.processed.map Prod.fst).Nodup) :
    ((active s r a).processed.map Prod.fst).Nodup := by
  cases a <;> simp only [active, activeCore, Action.async, waitStep, wake_processed,
    Bool.false_eq_true, ↓reduceIte]
  all_goals repeat' first | exact unique | apply progress_unique_copies | split
  all_goals simpa only [finish, recheck_processed] using unique

private theorem drive_unique (s : Slot) (n t : Nat) (a : Action)
    (unique : (s.processed.map Prod.fst).Nodup) :
    ((drive s n t a).processed.map Prod.fst).Nodup := by
  have close : (closeIfExpired s t).processed = s.processed := by
    unfold closeIfExpired
    repeat' first | rfl | apply wake_processed | split
  have prior : ((closeIfExpired s t).processed.map Prod.fst).Nodup := by rwa [close]
  unfold drive
  split
  · exact unique
  · dsimp only
    split
    · unfold retired
      repeat' first | exact prior | split
    · exact active_unique _ _ _ prior
    · exact prior

/-- At most one entry per physical copy over every action trace of a fresh tenure. -/
theorem unique_copies_trace (n id t : Nat) (i : Invocation) (es : List (Nat × Nat × Action)) :
    let s := es.foldl (fun b a => drive b a.1 a.2.1 a.2.2) (beginCall n id t i)
    (s.processed.map Prod.fst).Nodup := by
  have fresh : ((beginCall n id t i).processed.map Prod.fst).Nodup := by
    unfold beginCall
    split <;> exact List.nodup_nil
  generalize beginCall n id t i = b at fresh ⊢
  induction es generalizing b with
  | nil => exact fresh
  | cons a es ih => exact ih _ (drive_unique b a.1 a.2.1 a.2.2 fresh)

/-- The first failing gate is observable even when a receipt already exists. -/
theorem receipt_failure_first (m : System) (id : Nat) (e : RequestReceipt) (r : Request)
    (sent : m.traffic.find? (·.id == id) = some r)
    (why : UCode) (failed : requestFailure r m.now e = some why) :
    receiveRequest m id e = refuse m why := by
  simp [receiveRequest, sent, failed]

/-- Re-receipt cannot reopen the handler or repeat an existing dispatch. -/
theorem no_repeat_dispatch (m : System) (id : Nat) (e : RequestReceipt)
    (done : id ∈ m.dispatched) :
    let t := dispatch (receiveRequest m id e) id
    t.dispatched = m.dispatched ∧ t.handler = m.handler := by
  have once (b : System) (prior : id ∈ b.dispatched) :
      (dispatch b id).dispatched = b.dispatched ∧ (dispatch b id).handler = b.handler := by
    simp [dispatch, prior]
    split <;> first | exact ⟨rfl, rfl⟩ | split <;> exact ⟨rfl, rfl⟩
  have same : (receiveRequest m id e).dispatched = m.dispatched ∧
      (receiveRequest m id e).handler = m.handler := by
    unfold receiveRequest
    repeat' first | exact ⟨rfl, rfl⟩ | split
  have h := once (receiveRequest m id e) (by rwa [same.1])
  exact ⟨h.1.trans same.1, h.2.trans same.2⟩

/-! ## Forgotten handles -/

private def callerState (s : Slot) :=
  (s.forgotten, s.owned, s.released, s.observed, s.reg, s.wakes, s.dropped)

private theorem progress_caller (s : Slot) (r : Request) (a : Option Arrival)
    (gone : s.reg = none) : callerState (progress s r a) = callerState s := by
  unfold progress
  repeat' first | rfl | split
  all_goals simp [callerState, finish, gone]

private theorem forgotten_active (s : Slot) (r : Request) (a : Action)
    (lost : s.forgotten) (gone : s.reg = none) :
    callerState (active s r a) = callerState s := by
  cases a <;> simp [active, activeCore, Action.async, lost, wakeRetired, recheck, gone]
  all_goals repeat' split
  all_goals try rw [progress_caller _ _ _ (by simp [gone])]
  all_goals simp [callerState, finish, forgetHandle, lost, gone]

private theorem forgotten_drive (s : Slot) (n t : Nat) (a : Action)
    (lost : s.forgotten) (gone : s.reg = none) :
    callerState (drive s n t a) = callerState s := by
  unfold drive
  split
  · rfl
  · cases h : s.outcome with
    | some e => simp [closeIfExpired, h, retired, lost, callerState]
    | none =>
      cases hr : s.request with
      | none => simp [closeIfExpired, h, hr, callerState]
      | some r =>
        by_cases late : r.start + r.ttl < t
        · simp [closeIfExpired, h, hr, late, finish, wakeRetired, gone, retired, lost, callerState]
        · simp only [closeIfExpired, h, hr, gt_iff_lt, late, ↓reduceIte]
          exact forgotten_active _ _ _ lost gone

/-- Losing the handle retires its callback without running cleanup or committing cancellation. -/
theorem lose_pending (s : Slot) (r : Request) (t : Nat)
    (pending : s.outcome = none) (req : s.request = some r) (clock : s.now ≤ t)
    (live : t ≤ r.start + r.ttl) :
    drive s s.tenure t .lose = forgetHandle { s with now := t } := by
  simp [drive, closeIfExpired, pending, req, Nat.not_lt.mpr clock, Nat.not_lt.mpr live,
    Nat.max_eq_right clock, active, activeCore, Action.async]

/-- No extension of a forgotten tenure can use its caller access, callback, or release path.
Even after protocol commitment, every prior charge still excludes reuse. -/
theorem lost_charged (s : Slot) (lost : s.forgotten) (gone : s.reg = none)
    (held : s.owned ≠ []) (es : List (Nat × Nat × Action)) :
    let t := es.foldl (fun x a => drive x a.1 a.2.1 a.2.2) s
    t.forgotten ∧ t.owned = s.owned ∧ t.released = s.released ∧ t.observed = s.observed ∧
      t.reg = none ∧ t.wakes = s.wakes ∧ t.dropped = s.dropped ∧ available t = false := by
  induction es generalizing s with
  | nil => simp [lost, gone, available, held]
  | cons a es ih =>
    have eq := forgotten_drive s a.1 a.2.1 a.2.2 lost gone
    simp [callerState, lost, gone] at eq
    obtain ⟨lf, own, released, readBack, retiredReg, wake, drop⟩ := eq
    simpa only [List.foldl_cons, own, released, readBack, wake, drop] using
      ih _ lf retiredReg (by rwa [own])

/-! ## Boundary Theorems -/

private def w4Src : Uri := ⟨"a", 5, 1, 1, 0⟩
private def w4Meth : Uri := ⟨"b", 7, 1, 1, 1⟩
private def w4Inv : Invocation := { method := w4Meth, source := w4Src, micros := 10000 }
private def w4Ans : Response :=
  ⟨1, 0, w4Meth, w4Src, 10, .cs4, some (RawCode.ofUCode .ok), some [1], none⟩

private def passes : Prerequisites := ⟨true, true, true, true⟩

private def req (prot : Bool) : Request :=
  ⟨0, 100, w4Meth, w4Src, 10, .cs4, none, prot, false⟩

private def sentCall (prot : Bool) : Slot :=
  drive (beginCall 0 0 100 { w4Inv with protectedRoute := prot }) 0 100 (.submit .ok)

private def packet (r : Request) (t : Nat) (a : Response) (outer : Outer) (wire : ResponseWire) :
    Arrival :=
  let c : ResponseCopy := ⟨1, a, outer, some 100, some t⟩
  ⟨c, ⟨r, 0, t, c, passes, wire⟩⟩

private def receipt (t : Nat) : RequestReceipt :=
  ⟨req false, t, passes, .absent, true, false, .unchecked, false⟩

private def aborted : Response := { w4Ans with code := some 10 }

private def protectedReply (t : Nat) (w : ResponseWire) : Action :=
  let c : ResponseCopy := ⟨t, aborted, .header, some 100, some t⟩
  .response ⟨c, ⟨req true, 0, t, c, passes, w⟩⟩

/--  (`lateCancel`, `latePoll`, `otherSlot`):
for a call created at 100 with TTL 10, abandoning at 111 commits `DeadlineExceeded` (with
`dropped = true` recorded independently), polling at 111 commits `DeadlineExceeded`, and
invoking in the other slot at 111 closes slot `false` with `DeadlineExceeded`. -/
theorem defeats_late_cancel_and_other_slot :
    let started := drive (beginCall 0 0 100 w4Inv) 0 100 (.submit .ok)
    let afterAbandon := drive started 0 111 (.abandon {})
    let afterPoll := drive started 0 111 .poll
    let sys := run [(100, .invoke false w4Inv), (111, .invoke true w4Inv)]
    afterAbandon.outcome = some (.delivered (Delivery.ofUCode .deadlineExceeded)) ∧
    afterAbandon.dropped = true ∧
    afterPoll.outcome = some (.delivered (Delivery.ofUCode .deadlineExceeded)) ∧
    ((sys.slots false).map Slot.outcome) =
      some (some (.delivered (Delivery.ofUCode .deadlineExceeded))) := by decide

/--  (`unknownCode`):
received unrecognized signed 32-bit statuses `17` and `-1` propagate intact through `consume`
and `drive` without collapsing to `Ok` or `Unknown`, while mismatched decoded details are exposed
separately in `mismatchedDetails`. -/
theorem unknown_signed_codes_reach_caller :
    let started := drive (beginCall 0 0 100 w4Inv) 0 100 (.submit .ok)
    let r17 : Response := { w4Ans with code := some 17 }
    let rNeg : Response :=
      { w4Ans with
        code := some (-1)
        parsed := some { code := 14, message := some "mismatch" } }
    RawCode.toUCode? (17 : RawCode) = none ∧
    RawCode.toUCode? (-1 : RawCode) = none ∧
    (drive started 0 101 (.response (packet (req false) 101 r17 .plain .unchecked))).outcome =
      some (.delivered ⟨17, some [1], none, none, none, none⟩) ∧
    (drive started 0 101 (.response (packet (req false) 101 rNeg .plain .unchecked))).outcome =
      some (.delivered ⟨-1, some [1], none, some { code := 14, message := some "mismatch" },
        none, none⟩) := by decide

/--  (`fakeAdvisory`, `noAdvisoryTag`):
a refused/unprotected arrival NEVER populates `advisory`; an admitted non-terminal `.advisory k`
keeps the call pending and wins `timeoutReason`; and an admitted `.finalRefusal k` terminates
with `Aborted` AND `finalRefusalKind = some k`, distinct from an ordinary `.terminal` `Aborted`. -/
theorem advisory_refusal_and_final_tag_distinct :
    let pinv := { w4Inv with protectedRoute := true }
    let ps := drive (beginCall 0 0 100 pinv) 0 100 (.submit .ok)
    let unprot := packet (req true) 101 aborted .plain .unchecked
    let advResp := packet (req true) 101 aborted .header (.advisory .aborted 7)
    let finalResp := packet (req true) 101 aborted .header (.final .aborted 2)
    let ordAborted := packet (req true) 101 aborted .header (.ordinary .aborted)
    (drive ps 0 101 (.response unprot)).advisory = none ∧
    (drive ps 0 101 (.response unprot)).outcome = none ∧
    (drive ps 0 101 (.response unprot)).refused = 1 ∧
    (drive ps 0 101 (.response advResp)).advisory = some 7 ∧
    (drive ps 0 101 (.response advResp)).outcome = none ∧
    timeoutReason (drive ps 0 101 (.response advResp)) = .advisory 7 ∧
    (drive ps 0 101 (.response finalResp)).outcome =
      some (.delivered { code := RawCode.ofUCode .aborted, finalRefusalKind := some 2 }) ∧
    (drive ps 0 101 (.response ordAborted)).outcome =
      some (.delivered
        { code := RawCode.ofUCode .aborted
          bytes := some [1]
          finalRefusalKind := none }) := by decide

/--  (`lateHandler`):
transport receipt is explicit and checks request TTL; a request created at 100 with TTL 10
cannot be admitted at 112 (refused with `DeadlineExceeded`) nor dispatched without prior timely
receipt, whereas timely receipt at 105 admits dispatch. -/
theorem explicit_transport_receipt_blocks_late_dispatch :
    let lateNoRecv := run [(100, .register w4Meth .record), (100, .invoke false w4Inv),
      (100, .act false 0 (.submit .ok)), (112, .dispatch 0)]
    let lateRecv := run [(100, .register w4Meth .record), (100, .invoke false w4Inv),
      (100, .act false 0 (.submit .ok)), (112, .receive 0 (receipt 112)), (112, .dispatch 0)]
    let timelyRecv := run [(100, .register w4Meth .record), (100, .invoke false w4Inv),
      (100, .act false 0 (.submit .ok)), (105, .receive 0 (receipt 105)), (108, .dispatch 0)]
    lateNoRecv.dispatched = [] ∧
    lateRecv.dispatched = [] ∧
    lateRecv.refusals = [.deadlineExceeded, .notFound] ∧
    timelyRecv.dispatched = [0] := by decide

/-- Clock-read failure is recorded separately in `Slot.clockFailed` and never overwrites
the expiry refusal diagnostic (`timeoutReason`). -/
theorem timeoutReason_clockFailed_independent (s : Slot) (b : Bool) :
    timeoutReason { s with clockFailed := b } = timeoutReason s := rfl

/-- An admitted advisory kind always wins `timeoutReason`, ahead of any later ordinary refusal
and regardless of whether expiry occurred by deadline or by failed deadline-clock read. -/
theorem timeoutReason_advisory_precedence (s : Slot) (k : Nat) (h : s.advisory = some k) :
    timeoutReason s = .advisory k := by
  simp [timeoutReason, h]

/-- Ending a pending call via `.clockFailed` records `clockFailed = true` and `DeadlineExceeded`
while preserving the exact same `timeoutReason` (advisory, else last refusal, else deadline). -/
theorem clockFailed_preserves_timeoutReason (s : Slot) (r : Request) :
    let t := active s r .clockFailed
    t.outcome = some (.delivered (expiry s)) ∧
    t.clockFailed = true ∧
    timeoutReason t = timeoutReason s := by
  unfold active activeCore Action.async wakeRetired finish
  cases s.reg <;> simp [timeoutReason, Slot.lastRefusal] <;> split <;> rfl

/-- An admitted advisory followed by an ordinary refusal and then a failed deadline-clock read
still names the advisory in `timeoutReason` while recording `clockFailed = true`; without an
advisory, a prior ordinary refusal survives `.clockFailed` intact. -/
theorem clockFailed_advisory_and_refusal_trace :
    let pinv := { w4Inv with protectedRoute := true }
    let ps := drive (beginCall 0 0 100 pinv) 0 100 (.submit .ok)
    let advResp := protectedReply 101 (.advisory .aborted 5)
    let ordRef := protectedReply 102 (.rejected .unauthenticated)
    let sAdv := drive (drive (drive ps 0 101 advResp) 0 102 ordRef) 0 103 .clockFailed
    let sRef := drive (drive ps 0 102 ordRef) 0 103 .clockFailed
    sAdv.clockFailed = true ∧
    sAdv.outcome = some (.delivered { code := 4, timeout := some (.advisory 5) }) ∧
    timeoutReason sAdv = .advisory 5 ∧
    sRef.clockFailed = true ∧
    sRef.outcome = some (.delivered { code := 4, timeout := some (.refused .unauthenticated) }) ∧
    timeoutReason sRef = .refused .unauthenticated := by decide

/-! ## End-to-end regressions -/

/-- Missing required success bytes, including a missing protected header, keep the call open.
A permitted plain absence, a present empty value and a plain error without bytes all pass. -/
theorem payload_admission_trace :
    let missing := { w4Ans with code := none, body := none }
    let optional := { req false with allowAbsentPayload := true }
    let caller := drive (beginCall 0 0 100 { w4Inv with allowAbsentPayload := true })
      0 100 (.submit .ok)
    let take := fun (s : Slot) (x : Arrival) => (drive s 0 101 (.response x)).outcome
    let plain := take (sentCall false)
    let protectedTake := take (sentCall true)
    plain (packet (req false) 101 missing .absent .unchecked) = none ∧
    plain (packet (req false) 101 w4Ans .plain .unchecked) = none ∧
    protectedTake (packet (req true) 101 missing .absent (.ordinary .ok)) = none ∧
    protectedTake (packet (req true) 101 w4Ans .plain (.ordinary .ok)) = none ∧
    protectedTake (packet (req true) 101 w4Ans .header .unchecked) = none ∧
    take caller (packet optional 101 missing .absent .unchecked) =
      some (.delivered (Delivery.ofUCode .ok)) ∧
    plain (packet (req false) 101 { missing with body := some [] } .plain .plainChecked) =
      some (.delivered { code := 0, bytes := some [] }) ∧
    plain (packet (req false) 101 { missing with code := some (-1) } .absent .unchecked) =
      some (.delivered { code := -1 }) := by decide

/-- A wrong status, a fabricated kind, and an advisory outside the closed range all fail
independently, even with a matching request, header and fresh response. -/
theorem invalid_refusal_trace :
    let apply := fun a w => drive (sentCall true) 0 101
      (.response (packet (req true) 101 a .header w))
    let refused := fun (s : Slot) => s.outcome.isNone && s.advisory.isNone && s.refused == 1
    refused (apply w4Ans (.final .aborted 2)) ∧
    refused (apply w4Ans (.final .aborted 999)) ∧
    refused (apply aborted (.final .aborted 999)) ∧
    refused (apply aborted (.advisory .aborted 0)) ∧
    refused (apply aborted (.advisory .aborted 8)) ∧
    refused (apply aborted (.final .internal 2)) ∧
    refused (apply aborted (.ordinary .internal)) ∧
    refused (apply { w4Ans with code := some 17 } (.ordinary .unknown)) ∧
    (apply { w4Ans with code := none } (.ordinary .ok)).outcome =
      some (.delivered { code := 0, bytes := some [1] }) := by decide

/-- Changing only one binding leaves the pre-tie slot untouched, including its callback.
The unchanged packet can still complete that same tenure. -/
theorem rejects_unbound_evidence :
    let s := drive (sentCall false) 0 101 (.register 3)
    let x := packet (req false) 101 w4Ans .plain .plainChecked
    let rx := fun a => drive s 0 101 (.response a)
    let e := x.evidence
    let c := x.packet
    rx { x with evidence := { e with request := req true } } = s ∧
    rx { x with evidence := { e with tenure := 1 } } = s ∧
    rx { x with evidence := { e with sample := 102 } } = s ∧
    rx { x with packet := { c with serial := 2 } } = s ∧
    rx { x with packet := { c with response := { w4Ans with body := some [] } } } = s ∧
    rx { x with packet := { c with ageRead := some 102 } } = s ∧
    rx { x with evidence := { e with gates := { passes with peer := false } } } = s ∧
    (rx x).outcome = some (.delivered (consume w4Ans)) := by
  decide +kernel

/-- A tied positive-TTL packet needs both wall inputs. Zero skips age, but never waives
the independent caller deadline or positive request timeout. -/
theorem independent_age_and_acceptance :
    let take := fun t ttl born readAt member =>
      let c : ResponseCopy := ⟨3, { w4Ans with ttl }, .plain, born, readAt⟩
      let e := ResponseEvidence.mk (req false) 0 t c { passes with member } .plainChecked
      drive (sentCall false) 0 t (.response ⟨c, e⟩)
    let success := some (End.delivered (consume w4Ans))
    (take 101 1 none (some 100) true).outcome = none ∧
    (take 101 1 (some 99) none true).outcome = none ∧
    (take 101 1 (some 99) (some 101) true).outcome = none ∧
    (take 101 1 none none false).lastRefusal = some .ageUnavailable ∧
    (take 110 1 (some 99) (some 100) true).outcome = success ∧
    (take 110 0 none none true).outcome = success ∧
    (take 111 0 none none true).outcome = some (.delivered (Delivery.ofUCode .deadlineExceeded)) ∧
    (prepare 0 100 { w4Inv with micros := 0 }).toOption = none := by decide

/-- Competing failures stop at the first gate. A false decode flag is inapplicable only
when no application bytes are present. A different request or receipt time cannot pass. -/
theorem request_gate_precedence :
    let r := { req true with payload := some [7], method := { w4Meth with host := "" } }
    let fail := fun t (e : RequestReceipt) => requestFailure r t { e with receivedAt := t }
    let e : RequestReceipt := ⟨r, 101, passes, .header, false, false, .rejected, false⟩
    let checked := { e with preflight := true }
    let verified := { checked with wire := .verified }
    fail 111 { e with gates := ⟨false, false, false, false⟩ } = some .invalidArgument ∧
    fail 111 { e with gates := ⟨true, false, false, false⟩ } = some .failedPrecondition ∧
    fail 111 { e with gates := ⟨true, true, false, false⟩ } = some .unauthenticated ∧
    fail 111 { e with gates := ⟨true, true, true, false⟩ } = some .permissionDenied ∧
    fail 111 e = some .deadlineExceeded ∧ fail 101 e = some .invalidArgument ∧
    fail 101 checked = some .unauthenticated ∧ fail 101 verified = some .dataLoss ∧
    fail 101 { verified with decoded := true } = none ∧
    requestFailure r 102 { verified with decoded := true } = some .failedPrecondition ∧
    requestFailure r 101 (receipt 101) = some .failedPrecondition ∧
    requestFailure (req false) 101 { receipt 101 with allowAbsent := false } =
      some .invalidArgument ∧
    requestFailure (req false) 101 (receipt 101) = none := by decide

private def internalTrace (e : RequestReceipt) (x : Arrival) : System :=
  run [(100, .register w4Meth .record), (100, .invoke false { w4Inv with protectedRoute := true }),
    (100, .act false 0 (.submit .ok)), (100, .receive 0 e), (100, .dispatch 0),
    (100, .complete (.failure { code := .internal } false) .ok 100),
    (101, .deliver false 0 1 x),
    (102, .act false 0 .observe)]

/-- Internally generated Internal has no application body. Its dispatch needs server evidence,
and its observation still needs a verified header on precisely the reply handed off. -/
theorem internal_reply_needs_both_checks :
    let e : RequestReceipt := ⟨req true, 100, passes, .header, true, true, .verified, false⟩
    let a := { w4Ans with code := some 13, body := none }
    let x := packet (req true) 101 a .header (.ordinary .internal)
    let readBack := fun y => ((internalTrace e y).slots false).bind Slot.observed
    (internalTrace (receipt 100) x).dispatched = [] ∧
    (internalTrace { e with outer := .absent } x).dispatched = [] ∧
    (internalTrace { e with wire := .unchecked } x).dispatched = [] ∧
    (internalTrace e x).dispatched = [0] ∧
    (internalTrace e x).replies = [⟨a, 100, .internal⟩] ∧
    readBack (packet (req true) 101 a .absent (.ordinary .internal)) = none ∧
    readBack (packet (req true) 101 a .header .unchecked) = none ∧
    readBack (packet (req true) 101 w4Ans .header (.ordinary .ok)) = none ∧
    readBack x = some (Delivery.ofUCode .internal) := by decide

private def bothExpiryObservations (s : Slot) : Option Delivery × Option Delivery :=
  ((drive s 0 111 .observe).observed, (drive (drive s 0 106 .clockFailed) 0 107 .observe).observed)

/-- Both expiry edges expose the latest advisory, else the latest ordinary refusal, else
no refusal. Later ordinary failures cannot replace an advisory or conceal the deadline. -/
theorem observed_timeout_causes :
    let s := sentCall true
    let advance := fun t u w => drive t 0 u (protectedReply u w)
    let advised := advance (advance s 101 (.advisory .aborted 1)) 102 (.advisory .aborted 7)
    let later := advance advised 103 (.rejected .unauthenticated)
    let ordinary := advance (advance s 101 (.rejected .corrupt)) 102 (.rejected .unauthenticated)
    let adv : Delivery := { code := 4, timeout := some (.advisory 7) }
    let last : Delivery := { code := 4, timeout := some (.refused .unauthenticated) }
    let silent := Delivery.ofUCode .deadlineExceeded
    bothExpiryObservations later = (some adv, some adv) ∧
    bothExpiryObservations ordinary = (some last, some last) ∧
    bothExpiryObservations s = (some silent, some silent) ∧
    (progress { later with now := 111 } (req true) none).outcome =
      some (.delivered adv) := by decide

/-- Loss before, at and after commitment preserves the protocol result and charges.
An explicit abandonment instead runs the release pass. -/
theorem loss_and_abandonment_trace :
    let s := drive (sentCall false) 0 100 (.register 9)
    let p : Pass := { ready := [.request, .result, .callback] }
    let lost := drive s 0 101 .lose
    let early := drive lost 0 111 .poll
    let during := drive s 0 111 .lose
    let after := drive (drive s 0 111 .poll) 0 112 .lose
    let expired := some (End.delivered (Delivery.ofUCode .deadlineExceeded))
    let cleanup := fun t => drive (drive t 0 112 .observe) 0 113 (.cleanup p)
    let received := drive lost 0 102 (.response (packet (req false) 102 w4Ans .plain .plainChecked))
    let abandoned := drive s 0 101 (.abandon p)
    lost.outcome = none ∧ lost.reg = none ∧ (drive lost 0 102 (.register 10)).reg = none ∧
    (drive lost 0 102 (.abandon p)).owned = s.owned ∧
    received.outcome = some (.delivered (consume w4Ans)) ∧ received.wakes = [] ∧
    [early, during, after].all (fun t => t.forgotten && t.outcome == expired &&
      (cleanup t).observed.isNone && (cleanup t).owned == s.owned && !available (cleanup t)) ∧
    abandoned.outcome = some .abandoned ∧ available abandoned := by decide

/-! ## Composed response and request regressions -/

private def localMethod : Uri := { w4Meth with host := "" }
private def localRequest : Request := { req true with method := localMethod, payload := some [7] }
private def localReceipt : RequestReceipt :=
  ⟨localRequest, 100, passes, .header, false, true, .verified, true⟩

private def localSent : System :=
  let i := { w4Inv with method := localMethod, protectedRoute := true, payload := some [7] }
  run [(100, .register localMethod .record), (100, .invoke false i),
    (100, .act false 0 (.submit .ok))]

private def localReceived := step localSent 100 (.receive 0 localReceipt)
private def completedAt (created : Nat) :=
  step (step localReceived 100 (.dispatch 0)) 100
    (.complete (.failure { code := .aborted } false) .ok created)

private def localAnswer : Response := { aborted with source := localMethod, body := none }

private def arrivalAt (wire : ResponseWire) (wall : Option Nat := some 102) (serial : Nat := 1)
    (created : Option Nat := some 100) (member := true) : Arrival :=
  let c : ResponseCopy := ⟨serial, localAnswer, .header, created, wall⟩
  ⟨c, ⟨localRequest, 0, 102, c, { passes with member }, wire⟩⟩

private def direct (m : System) (x : Arrival) := step m 102 (.act false 0 (.response x))
private def routed (x : Arrival) (created : Nat := 100) :=
  step (completedAt created) 102 (.deliver false 0 1 x)

private def readAt (m : System) (t : Nat) : Option Delivery :=
  ((step m t (.act false 0 .observe)).slots false).bind Slot.observed

private def timeoutPair (m : System) :=
  (readAt m 111, readAt (step m 103 (.act false 0 .clockFailed)) 104)

private def bothTimeouts (reason : TimeoutReason) :=
  let d : Delivery := { code := 4, timeout := some reason }
  (some d, some d)

/-- PC-01. One bodyless application Aborted cannot be relabeled as either refusal class
by delivery or by re-presenting the same local reply to the direct ingress. Independent
verified refusal answers retain their final or advisory semantics. -/
theorem ordinary_aborted_is_bound :
    let m := completedAt 100
    let ordinary := arrivalAt (.ordinary .aborted)
    let final := arrivalAt (.final .aborted 1)
    let advisory := arrivalAt (.advisory .aborted 1)
    let refused := bothTimeouts (.refused .inconsistentEvidence)
    m.dispatched = [0] ∧ m.replies = [⟨localAnswer, 100, .aborted⟩] ∧
    readAt (routed ordinary) 103 = some { code := 10 } ∧
    readAt (routed final) 103 = none ∧ readAt (routed advisory) 103 = none ∧
    timeoutPair (routed final) = refused ∧ timeoutPair (routed advisory) = refused ∧
    timeoutPair (direct m final) = refused ∧ timeoutPair (direct m advisory) = refused ∧
    readAt (direct localSent final) 103 = some { code := 10, finalRefusalKind := some 1 } ∧
    timeoutPair (direct localSent advisory) = bothTimeouts (.advisory 1) := by decide +kernel

/-- PC-02. The creation timestamp, ingress age read and acceptance sample are independent.
Both entry points keep the same age refusal. An unrelated timestamp cannot extend the TTL. -/
theorem internal_response_clocks :
    let fresh := arrivalAt (.ordinary .aborted) (some 101)
    let old := arrivalAt (.ordinary .aborted) (some 111)
    let remote := arrivalAt (.ordinary .aborted) (some 910) 1 (some 900)
    let expired := bothTimeouts (.refused .responseExpired)
    let missing := bothTimeouts (.refused .ageUnavailable)
    let ok := some (Delivery.ofUCode .aborted)
    readAt (routed fresh) 103 = ok ∧ readAt (direct localSent fresh) 103 = ok ∧
    timeoutPair (routed old) = expired ∧ timeoutPair (direct localSent old) = expired ∧
    ((routed old).slots false).map Slot.refused = some 1 ∧
    timeoutPair (routed (arrivalAt (.ordinary .aborted) none)) = missing ∧
    timeoutPair (routed (arrivalAt (.ordinary .aborted) (some 101) 1 none)) = missing ∧
    readAt (routed remote 900) 103 = ok ∧
    (routed remote).refusals = [.failedPrecondition] ∧ readAt (routed remote) 103 = none := by
  decide +kernel

/-- PC-N1. An empty protected source needs membership before age. A fully named protected
source bypasses lookup even when no membership proof was supplied. -/
theorem applicable_membership_before_age :
    let bad := arrivalAt (.ordinary .aborted) (some 111) 1 (some 100) false
    let named := packet (req true) 102 aborted .header (.ordinary .aborted)
    let bypass := { named with evidence :=
      { named.evidence with gates := { passes with member := false } } }
    timeoutPair (direct localSent bad) = bothTimeouts (.refused .undeclaredSource) ∧
    timeoutPair (routed bad) = bothTimeouts (.refused .undeclaredSource) ∧
    (drive (sentCall true) 0 102 (.response bypass)).outcome =
      some (.delivered (consume aborted)) := by decide +kernel

/-- PC-03. Both expiry paths name the last ordinary cause. A later ordinary failure
updates refusal history without displacing an admitted advisory. -/
theorem distinct_observed_refusals :
    let mismatch := arrivalAt (.ordinary .internal)
    let corrupt := arrivalAt (.final .aborted 8)
    let unknown := arrivalAt (.ordinary .aborted) (member := false)
    let advised := direct localSent (arrivalAt (.advisory .aborted 1) (serial := 2))
    let later := direct advised mismatch
    let ordinary := direct (direct localSent mismatch) (arrivalAt (.final .aborted 8) (serial := 2))
    timeoutPair (direct localSent mismatch) = bothTimeouts (.refused .statusMismatch) ∧
    timeoutPair (direct localSent corrupt) = bothTimeouts (.refused .corrupt) ∧
    timeoutPair (direct localSent unknown) = bothTimeouts (.refused .undeclaredSource) ∧
    timeoutPair ordinary = bothTimeouts (.refused .corrupt) ∧
    (later.slots false).bind Slot.lastRefusal = some .statusMismatch ∧
    timeoutPair later = bothTimeouts (.advisory 1) ∧
    wireClass (req true) (packet (req true) 102 w4Ans .header .unchecked).packet
      (.final .aborted 1) = .refused .statusMismatch ∧
    wireClass (req true) (packet (req true) 102 w4Ans .header .unchecked).packet
      (.final .aborted 8) = .refused .corrupt := by decide +kernel

/-- PC-04. A replay, including one that changes verdict, is inert. A second physical
copy at the same sample counts independently and a fresh valid retry can complete. -/
theorem per_copy_refusal_count :
    let bad := arrivalAt (.ordinary .internal)
    let first := direct localSent bad
    let same := direct first bad
    let other := direct first (arrivalAt (.ordinary .internal) (serial := 2))
    let ok := arrivalAt (.ordinary .aborted)
    (first.slots false).map Slot.refused = some 1 ∧
    (same.slots false).map Slot.refused = some 1 ∧ same.slots false = first.slots false ∧
    (other.slots false).map Slot.refused = some 2 ∧
    (other.slots false).map Slot.processed =
      some [(2, some .statusMismatch), (1, some .statusMismatch)] ∧
    (direct first ok).slots false = first.slots false ∧
    readAt (direct first (arrivalAt (.ordinary .aborted) (serial := 2))) 103 =
      some { code := 10 } := by decide +kernel

/-- PC-05. A duplicate request copy still fails its own first gate. Neither failed nor
successful later copies can replace the first receipt or dispatch a second handler. -/
theorem check_each_request_copy :
    let bad := { localReceipt with gates := { passes with envelope := false } }
    let failed := step localReceived 100 (.receive 0 bad)
    let later := step failed 101 (.receive 0 { localReceipt with receivedAt := 101 })
    let done := step (step later 101 (.dispatch 0)) 101 (.complete (.success []) .ok 103)
    let again := step (step done 102 (.receive 0 { localReceipt with receivedAt := 102 }))
      102 (.dispatch 0)
    requestFailure localRequest 100 bad = some .invalidArgument ∧
    (step localSent 100 (.receive 0 bad)).refusals = [.invalidArgument] ∧
    failed.refusals = [.invalidArgument] ∧ failed.received = [localReceipt] ∧
    later.refusals = [.invalidArgument, .failedPrecondition] ∧ later.received = [localReceipt] ∧
    again.received = [localReceipt] ∧ again.dispatched = [0] ∧ again.handler = none := by
  decide +kernel

/-! ## Configured correlation, queued response admission and refusal provenance -/

/-- A named host is never aliased or case-folded, even with a configured local name. -/
theorem named_source_unchanged (host : String) (u : Uri) (named : u.host.isEmpty = false) :
    resolveLocal host u = u := by
  simp [resolveLocal, named]

/-- The raw sender gate is independent of any later age, payload or wire result. -/
theorem raw_membership_first (s : Slot) (r : Request) (x : Arrival) (hit : tied s r x)
    (prot : r.protectedRoute) (raw : x.packet.response.source.host.isEmpty)
    (missing : x.evidence.gates.member = false) :
    classify s r x = some (.refused .undeclaredSource) := by
  simp [classify, hit, prot, raw, missing]

/-- The handler attests the ordinary status. The received outer field alone supplies
the comparison operand, including omission and unknown signed codes. -/
theorem handler_outer_mismatch (q : HandlerReply) (r : Request) (c : ResponseCopy)
    (prot : r.protectedRoute) (header : c.outer = .header)
    (bad : c.response.code.getD 0 ≠ RawCode.ofUCode q.status) :
    wireClass r c (q.bindWire (.ordinary q.status)) = .refused .statusMismatch := by
  simp [wireClass, HandlerReply.bindWire, prot, header, bad]

/-- The first refusing gate determines one new entry, regardless of the cause. -/
theorem refusal_recorded (s : Slot) (r : Request) (x : Arrival) (why : RefusalCause)
    (pending : s.outcome = none) (req : s.request = some r) (live : s.now ≤ r.start + r.ttl)
    (failed : classify s r x = some (.refused why)) :
    let t := progress s r (some x)
    t.processed = (x.packet.serial, some why) :: s.processed ∧ t.refused = s.refused + 1 ∧
      t.lastRefusal = some why ∧ t.advisory = s.advisory ∧ t.outcome = none := by
  simp [progress, pending, req, Nat.not_lt.mpr live, failed, Slot.refused, Slot.lastRefusal]

private def namedServer : Uri := ⟨"server-a.example", 0x8000, 1, 1, 1⟩
private def namedClient : Uri := ⟨"client-a.example", 0x8002, 1, 1, 0⟩
private def rawServer := { namedServer with host := "" }
private def namedRequest : Request :=
  ⟨0, 0, namedServer, namedClient, 100, .cs4, none, true, false⟩

private def issued (host : String) : System :=
  let i : Invocation := {
    method := namedServer, source := namedClient, micros := 100000
    protectedRoute := true, localAuthority := host }
  run [(0, .invoke false i), (0, .act false 0 (.submit .ok))]

private def incoming (u : Uri) (w : ResponseWire) (t : Nat := 40) (n : Nat := 8)
    (id : Nat := 3) : Arrival :=
  let a : Response := ⟨id, 0, u, namedClient, 100, .cs4, some 10, none, none⟩
  let c : ResponseCopy := ⟨n, a, .header, some 20, some t⟩
  ⟨c, ⟨namedRequest, 0, t, c, { passes with member := false }, w⟩⟩

private def at40 (m : System) (x : Arrival) := step m 40 (.act false 0 (.response x))
private def observedPair (m : System) :=
  (readAt m 101, readAt (step m 41 (.act false 0 .clockFailed)) 42)

private def history (m : System) :=
  ((m.slots false).map Slot.refused, (m.slots false).bind Slot.lastRefusal)

#guard resolveLocal namedServer.host rawServer == namedServer
#guard resolveLocal "*" rawServer == rawServer
#guard resolveLocal "Server-A.example" rawServer == rawServer

/-- R2-PC-01. The named-only method sees a tied raw empty sender at 40 ms. Membership
refuses it before the unchecked wire. Advice at 20 ms outranks this refusal at expiry. -/
theorem configured_local_membership :
    let m := issued namedServer.host
    let x := incoming rawServer .unchecked
    let tiedSlot := (closeAllDue m 40).slots false
    let refused := at40 m x
    let advised := step m 20 (.act false 0 (.response
      (incoming namedServer (.advisory .aborted 5) 20 7)))
    let later := at40 advised x
    let good := incoming namedServer (.ordinary .aborted) 40 9
    tiedSlot.bind Slot.request = some namedRequest ∧
    tiedSlot.map (fun s => tied s namedRequest x) = some true ∧
    x.packet.response.source = rawServer ∧ x.evidence.checked = x.packet ∧
    history refused = (some 1, some .undeclaredSource) ∧ readAt refused 40 = none ∧
    history (at40 refused x) = history refused ∧
    observedPair refused = bothTimeouts (.refused .undeclaredSource) ∧
    history later = history refused ∧ observedPair later = bothTimeouts (.advisory 5) ∧
    readAt (at40 refused good) 40 = some { code := 10 } ∧
    readAt (at40 m good) 40 = some { code := 10 } := by decide +kernel

/-- Without the configured name there is no tie. Neither aliases, wildcard addresses,
changed numeric fields nor evidence checked on the resolved copy can acquire the tie. -/
theorem configured_correlation_controls :
    let m := issued namedServer.host
    let x := incoming rawServer .unchecked
    let y := incoming namedServer .unchecked
    let inert := fun sys a => (at40 sys a).slots false = (closeAllDue sys 40).slots false
    inert (issued "") x ∧ inert (issued "other.example") x ∧ inert (issued "*") x ∧
    inert m (incoming { namedServer with host := "other.example" } .unchecked) ∧
    inert m (incoming { rawServer with host := "*" } .unchecked) ∧
    inert m (incoming { rawServer with resource := 2 } .unchecked) ∧
    inert m { x with evidence := y.evidence } ∧
    inert m { x with evidence := { x.evidence with tenure := 1 } } ∧
    history (at40 m y) = (some 1, some .failedPrecondition) := by decide +kernel

/-- A real queued reply uses the same address context on both paths. A passing raw
membership check reaches the wire. A refusal cannot inherit a prior corrupt verdict. -/
theorem queued_raw_membership :
    let e : RequestReceipt := ⟨namedRequest, 0, passes, .header, false, true, .verified, true⟩
    let m := step (step (step (step (issued namedServer.host) 0 (.register namedServer .record))
      0 (.receive 0 e)) 0 (.dispatch 0)) 20 (.complete (.failure { code := .aborted } false) .ok 20)
    let x := incoming rawServer (.ordinary .aborted) 40 8 1
    let permitted := { x with evidence := { x.evidence with gates := passes } }
    let prior := step m 20 (.act false 0 (.response
      (incoming namedServer (.rejected .corrupt) 20 7)))
    let refused := step prior 40 (.deliver false 0 1 x)
    history (at40 m x) = (some 1, some .undeclaredSource) ∧
    history prior = (some 1, some .corrupt) ∧
    refused.refusals = [] ∧ history refused = (some 2, some .undeclaredSource) ∧
    observedPair refused = bothTimeouts (.refused .undeclaredSource) ∧
    readAt (step m 40 (.deliver false 0 1 permitted)) 40 = some { code := 10 } := by
  decide +kernel

private def alterReply (x : Arrival) (a : Response) : Arrival :=
  let c := { x.packet with response := a }
  ⟨c, { x.evidence with checked := c }⟩

private def wrongOuter (serial : Nat := 1) (code : Option RawCode := some 0) :=
  alterReply (arrivalAt (.ordinary .aborted) (serial := serial)) { localAnswer with code }

#guard history (routed (wrongOuter 1)) == (some 1, some .statusMismatch)
#guard history (routed (wrongOuter 1 none)) == (some 1, some .statusMismatch)
#guard history (routed (wrongOuter 1 (some (-1)))) == (some 1, some .statusMismatch)

/-- R2-PC-02. The same ordinary Aborted handoff with explicit outer OK is refused once
on either entry. Both expiry paths name it, including after an earlier age refusal. -/
theorem queued_outer_status_mismatch :
    let m := completedAt 100
    let x := wrongOuter 1
    let a := direct m x
    let b := routed x
    let mismatch := bothTimeouts (.refused .statusMismatch)
    let stale := routed (arrivalAt (.ordinary .aborted) (some 111))
    let mixed := direct stale (wrongOuter 2)
    let retry := arrivalAt (.ordinary .aborted) (some 101) 3
    a.refusals = [] ∧ b.refusals = [] ∧
    history a = (some 1, some .statusMismatch) ∧ history b = history a ∧
    readAt a 103 = none ∧ readAt b 103 = none ∧
    timeoutPair a = mismatch ∧ timeoutPair b = mismatch ∧
    (direct b x).slots false = b.slots false ∧
    history stale = (some 1, some .responseExpired) ∧
    history mixed = (some 2, some .statusMismatch) ∧ timeoutPair mixed = mismatch ∧
    readAt (direct mixed retry) 103 = some { code := 10 } ∧
    readAt (step a 102 (.deliver false 0 1 retry)) 103 = some { code := 10 } := by
  decide +kernel

/-- A changed outer status cannot hide an earlier failure or substitute a payload. -/
theorem queued_outer_controls :
    let x := wrongOuter 1
    let wire := fun w => { x with evidence := { x.evidence with wire := w } }
    let age := alterReply (arrivalAt (.ordinary .aborted) (some 111)) x.packet.response
    let ok := arrivalAt (.ordinary .aborted)
    let forged := alterReply ok { localAnswer with body := some [9] }
    history (routed age) = (some 1, some .responseExpired) ∧
    history (routed (wire (.rejected .identityMismatch))) = (some 1, some .identityMismatch) ∧
    history (routed (wire (.rejected .undeclaredID))) = (some 1, some .undeclaredID) ∧
    history (routed (wire (.rejected .echoMismatch))) = (some 1, some .echoMismatch) ∧
    history (routed (wire (.advisory .aborted 5))) = (some 1, some .inconsistentEvidence) ∧
    history (routed (wire (.final .aborted 5))) = (some 1, some .inconsistentEvidence) ∧
    (routed forged).refusals = [.failedPrecondition] ∧
    (direct (completedAt 100) forged).refusals = [.failedPrecondition] ∧
    readAt (routed forged) 103 = none := by decide +kernel

#guard RefusalCause.identityMismatch != RefusalCause.undeclaredID
#guard RefusalCause.undeclaredID != RefusalCause.undeclaredSource

/-- R2-PC-03. A declared wrong server and an undeclared ID remain distinct all the way
to observation. Each fresh copy counts once. A later valid reply can still complete. -/
theorem data_id_refusal_history :
    let m := issued namedServer.host
    let wrong := incoming namedServer (.rejected .identityMismatch)
    let unknown := incoming namedServer (.rejected .undeclaredID) 40 9
    let a := at40 m wrong
    let b := at40 a unknown
    let advised := step m 20 (.act false 0 (.response
      (incoming namedServer (.advisory .aborted 5) 20 7)))
    let later := at40 (at40 advised wrong) unknown
    let ok := incoming namedServer (.ordinary .aborted) 40 10
    history a = (some 1, some .identityMismatch) ∧
    observedPair a = bothTimeouts (.refused .identityMismatch) ∧
    history b = (some 2, some .undeclaredID) ∧
    (b.slots false).map Slot.processed =
      some [(9, some .undeclaredID), (8, some .identityMismatch)] ∧
    observedPair b = bothTimeouts (.refused .undeclaredID) ∧
    (at40 b unknown).slots false = b.slots false ∧
    history later = history b ∧ observedPair later = bothTimeouts (.advisory 5) ∧
    readAt (at40 a ok) 40 = some { code := 10 } ∧
    readAt (at40 b ok) 40 = some { code := 10 } := by decide +kernel

/-- R2-PC-N1. A second issuer may reuse the first issuer's ID on another request.
Direct ingress succeeds. The unrelated local queue cannot supply a delivery for it. -/
theorem reply_id_scoped_to_request :
    let other : Uri := ⟨"other", 8, 1, 1, 1⟩
    let i := { w4Inv with method := other, protectedRoute := true, payload := some [7] }
    let m := step (step (completedAt 100) 100 (.invoke true i)) 100 (.act true 1 (.submit .ok))
    let r := { localRequest with id := 2, method := other }
    let a := { localAnswer with reqid := 2, source := other, code := some 0, body := some [9] }
    let c : ResponseCopy := ⟨32, a, .header, some 100, some 101⟩
    let x : Arrival := ⟨c, ⟨r, 1, 102, c, passes, .ordinary .ok⟩⟩
    let ok := step m 102 (.act true 1 (.response x))
    m.replies = [⟨localAnswer, 100, .aborted⟩] ∧ m.traffic = [localRequest, r] ∧
    (step m 102 (.deliver true 1 1 x)).refusals = [.notFound] ∧
    ok.refusals = [] ∧ ((step ok 103 (.act true 1 .observe)).slots true).bind Slot.observed =
      some { code := 0, bytes := some [9] } := by decide +kernel

/-! ## Queued diagnostic bytes without a predecoded UStatus -/

/-- An omitted decode cannot block a matching handoff on either route. Binding changes
only the wire verdict. The receiver's packet and the checked copy remain untouched. -/
theorem bind_without_diagnostic (m : System) (x : Arrival) (q : HandlerReply)
    (queued : m.replies.find? (·.answers x.packet.response) = some q)
    (omitted : x.packet.response.parsed = none)
    (payload : x.packet.response.body = q.response.body)
    (method : x.evidence.request.method = q.response.source)
    (client : x.evidence.request.source = q.response.sink)
    (ttl : x.packet.response.ttl = q.response.ttl)
    (priority : x.packet.response.priority = q.response.priority)
    (plain : x.evidence.request.protectedRoute = false → x.packet.response.code = q.response.code)
    (created : x.packet.response.ttl ≠ 0 → ∀ t ∈ x.packet.createdAt, t = q.createdAt) :
    let e := { x.evidence with wire := q.bindWire x.evidence.wire }
    bindAction m (.response x) = some (.response { x with evidence := e }) := by
  have ids := List.find?_some queued
  simp [HandlerReply.answers] at ids
  have age : (x.packet.response.ttl != 0 &&
      x.packet.createdAt.any (· != q.createdAt)) = false := by
    by_cases zero : x.packet.response.ttl = 0
    · simp [zero]
    · cases h : x.packet.createdAt with
      | none => simp [Option.any]
      | some t => simp [Option.any, created zero t h]
  have code : (if x.evidence.request.protectedRoute then q.response.code
      else x.packet.response.code) = q.response.code := by
    cases h : x.evidence.request.protectedRoute
    · exact plain h
    · rfl
  simp only [bindAction, queued, age]
  simp [code, omitted, payload, method, client, ttl, priority, ← ids.1, ← ids.2]

-- R3-PC-01. Serialized response, server 21, echo 40 and (1,1), ordinary Aborted.
-- The CRC-64/XZ covers the first 40 octets followed by [8,10]. The verifier runs
-- separately from this neutral model. Only the trimmed payload reaches Response.
private def diagnosticFrame : Bytes :=
  [0, 0, 0, 21, 0, 0, 0, 50, 0, 0, 0, 0, 0, 1, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 40, 3, 1, 0, 10,
   0, 0, 0, 0, 0, 0, 0, 0, 207, 196, 140, 66, 60, 80, 35, 49, 8, 10]

private def diagnosticBody := diagnosticFrame.drop 48
private def diagnosticError : Status := { code := .aborted }
private def diagnosticRequest := { namedRequest with payload := some [7] }

/-- Fixture status codec: a single-entry registration in the private-use range `0xF000`
(`basics/payload_encoding_registry.adoc`). It represents only the aborted status, its writer is
the constant `[8, 10]` and its reader accepts exactly those octets, so the conjuncts stated
against it fix the frame body and nothing more. The neutral model is codec-parametric: the
same trace under the real Protobuf registration is the single statement
`UPProtocol.Profile.Execution.Protobuf.queued_diagnostic_protobuf`, and the octets themselves are
`UPProtocol.Wires.Protobuf.aborted_status_vector`. -/
private def diagnosticCodec : UPProtocol.Basics.StatusCodec :=
  ⟨0xF000, fun s => s == diagnosticError.toReceived.toBasics, fun _ => [8, 10],
    fun bs => if bs == [8, 10] then some diagnosticError.toReceived.toBasics else none, []⟩

private def diagnosticQueueWith (c : UPProtocol.Basics.StatusCodec) : System :=
  let i : Invocation := {
    method := namedServer, source := namedClient, micros := 100000, payload := some [7]
    protectedRoute := true, localAuthority := namedServer.host }
  let e : RequestReceipt := ⟨diagnosticRequest, 1, passes, .header, false, true, .verified, true⟩
  runFrom { statusCodec := c }
    [(0, .register namedServer .record), (0, .invoke false i), (0, .act false 0 (.submit .ok)),
    (1, .receive 0 e), (2, .dispatch 0), (20, .complete (.failure diagnosticError true) .ok 20)]

private def diagnosticQueue : System := diagnosticQueueWith diagnosticCodec

private def diagnosticCopy (code : RawCode) (parsed : Option ReceivedStatus := none)
    (serial : Nat := 5) : Arrival :=
  let a : Response :=
    ⟨1, 0, namedServer, namedClient, 100, .cs4, some code, some diagnosticBody, parsed⟩
  let c : ResponseCopy := ⟨serial, a, .header, some 20, some 40⟩
  ⟨c, ⟨diagnosticRequest, 0, 40, c, passes, .ordinary .aborted⟩⟩

private def diagnosticRaw : Arrival :=
  let x := diagnosticCopy 10
  let a := alterReply x { x.packet.response with source := rawServer }
  let e := { a.evidence with gates := { passes with member := false }, wire := .unchecked }
  { a with evidence := e }

private def deliverDiagnostic (x : Arrival) := step diagnosticQueue 40 (.deliver false 0 1 x)

private def pendingDiagnostic (m : System) (why : RefusalCause) : Bool :=
  m.refusals.isEmpty && (m.slots false).any (fun s =>
    s.outcome.isNone && s.advisory.isNone && s.processed == [(5, some why)]) &&
    history m == (some 1, some why) && observedPair m == bothTimeouts (.refused why)

#guard diagnosticFrame.length == 50 && diagnosticBody == [8, 10]
#guard pendingDiagnostic (deliverDiagnostic (diagnosticCopy 0)) .statusMismatch
#guard pendingDiagnostic (at40 diagnosticQueue (diagnosticCopy 0)) .statusMismatch
#guard pendingDiagnostic (deliverDiagnostic diagnosticRaw) .undeclaredSource
#guard pendingDiagnostic (at40 diagnosticQueue diagnosticRaw) .undeclaredSource
#guard readAt (deliverDiagnostic (diagnosticCopy 10)) 40 ==
  some { code := 10, bytes := some [8, 10] }

/-- The fixture codec's checked writer yields the frame body `[8, 10]` and its reader accepts it
(true by construction of `diagnosticCodec`; the real-codec statement is
`UPProtocol.Profile.Execution.Protobuf.queued_diagnostic_protobuf`). The absence of a receiver
decode does not mask an outer mismatch or a failed raw membership check. Each ingress counts
one refusal and names it on strict expiry at 101 or failed clock at 41. -/
theorem queued_diagnostic_refusals :
    let x := diagnosticCopy 0
    let y := diagnosticRaw
    let sent := (diagnosticCopy 10 (some diagnosticError.toReceived)).packet.response
    diagnosticError.write? diagnosticCodec = some diagnosticBody ∧
    diagnosticCodec.read? diagnosticBody = some diagnosticError.toReceived.toBasics ∧
    diagnosticQueue.replies = [⟨sent, 20, .aborted⟩] ∧
    pendingDiagnostic (deliverDiagnostic x) .statusMismatch ∧
    pendingDiagnostic (at40 diagnosticQueue x) .statusMismatch ∧
    pendingDiagnostic (deliverDiagnostic y) .undeclaredSource ∧
    pendingDiagnostic (at40 diagnosticQueue y) .undeclaredSource := by decide +kernel

/-- Acceptance preserves the actual receiver view. Replaying the refused serial with
corrected status is inert. A fresh copy with matching details can complete the call. -/
theorem queued_diagnostic_delivery :
    let x := diagnosticCopy 10
    let bytesOnly : Delivery := { code := 10, bytes := some [8, 10] }
    let prior := deliverDiagnostic (diagnosticCopy 0)
    let retry := diagnosticCopy 10 (some diagnosticError.toReceived) 6
    readAt (deliverDiagnostic x) 40 = some bytesOnly ∧
    readAt (at40 diagnosticQueue x) 40 = some bytesOnly ∧
    (at40 prior x).slots false = prior.slots false ∧
    readAt (at40 prior retry) 40 =
      some { bytesOnly with details := some diagnosticError.toReceived } := by
  decide +kernel

/-- Omission grants no permission to replace bytes, assert a conflicting decode, use
another copy's evidence or promote an ordinary handler error to an advisory. -/
theorem queued_diagnostic_controls :
    let x := diagnosticCopy 10
    let altered := alterReply x { x.packet.response with body := some [8, 3] }
    let conflict := diagnosticCopy 10 (some { code := 3 })
    let invented := diagnosticCopy 10 (some { code := 10, message := some "extra" })
    let detailed := diagnosticCopy 10 (some diagnosticError.toReceived)
    let stale := { x with evidence := detailed.evidence }
    let forged := { x with evidence := { x.evidence with wire := .advisory .aborted 5 } }
    (deliverDiagnostic altered).refusals = [.failedPrecondition] ∧
    (at40 diagnosticQueue altered).refusals = [.failedPrecondition] ∧
    (deliverDiagnostic conflict).refusals = [.failedPrecondition] ∧
    (at40 diagnosticQueue conflict).refusals = [.failedPrecondition] ∧
    (deliverDiagnostic invented).refusals = [.failedPrecondition] ∧
    (deliverDiagnostic stale).slots false = (closeAllDue diagnosticQueue 40).slots false ∧
    pendingDiagnostic (deliverDiagnostic forged) .inconsistentEvidence := by decide +kernel


/-- Every observation of `queued_diagnostic_refusals` and `queued_diagnostic_delivery`, with the
provider's status codec `c` in place of the fixture codec. It is `true` for the fixture
(`queued_diagnostic_holds_fixture`); a wire binding instantiates `c` with its registration. -/
def queuedDiagnosticHolds (c : UPProtocol.Basics.StatusCodec) : Bool :=
  let q := diagnosticQueueWith c
  let deliver := fun (x : Arrival) => step q 40 (.deliver false 0 1 x)
  let x := diagnosticCopy 0
  let y := diagnosticRaw
  let z := diagnosticCopy 10
  let sent := (diagnosticCopy 10 (some diagnosticError.toReceived)).packet.response
  let bytesOnly : Delivery := { code := 10, bytes := some [8, 10] }
  let prior := deliver (diagnosticCopy 0)
  let retry := diagnosticCopy 10 (some diagnosticError.toReceived) 6
  diagnosticError.write? c == some diagnosticBody &&
    c.read? diagnosticBody == some diagnosticError.toReceived.toBasics &&
    q.replies == [⟨sent, 20, .aborted⟩] &&
    pendingDiagnostic (deliver x) .statusMismatch &&
    pendingDiagnostic (at40 q x) .statusMismatch &&
    pendingDiagnostic (deliver y) .undeclaredSource &&
    pendingDiagnostic (at40 q y) .undeclaredSource &&
    readAt (deliver z) 40 == some bytesOnly &&
    readAt (at40 q z) 40 == some bytesOnly &&
    decide ((at40 prior z).slots false = prior.slots false) &&
    readAt (at40 prior retry) 40 ==
      some { bytesOnly with details := some diagnosticError.toReceived }

/-- The packaged observations hold for the fixture codec. -/
theorem queued_diagnostic_holds_fixture : queuedDiagnosticHolds diagnosticCodec = true := by
  decide +kernel

/-! ## Fieldless responses follow the registered codec (`OPT1B-R2-1`) -/

/-- Fixture fieldless serialization: an eight-octet frame, nonempty as in formats whose empty
message still carries a header. -/
private def framedEmpty : Bytes := [0, 9, 0, 0, 0, 0, 0, 0]

/-- Fixture registration in the private-use range `0xF001` (`basics/payload_encoding_registry.adoc`)
representing no status detail, whose fieldless message is `framedEmpty`. -/
private def framedCodec : UPProtocol.Basics.StatusCodec :=
  { UPProtocol.Basics.StatusCodec.unsupported with encoding := 0xF001, encodeEmpty := framedEmpty }

/-- A fieldless method served under codec `c`: register `.empty`, invoke, submit, receive,
dispatch and complete with handler bytes `[99]`, which the codec's `encodeEmpty` replaces. -/
private def fieldlessQueue (c : UPProtocol.Basics.StatusCodec) : System :=
  let i : Invocation := {
    method := namedServer, source := namedClient, micros := 100000, payload := some [7]
    protectedRoute := true, localAuthority := namedServer.host }
  let e : RequestReceipt := ⟨diagnosticRequest, 1, passes, .header, false, true, .verified, true⟩
  runFrom { statusCodec := c }
    [(0, .register namedServer .empty), (0, .invoke false i), (0, .act false 0 (.submit .ok)),
    (1, .receive 0 e), (2, .dispatch 0), (20, .complete (.success [99]) .ok 20)]

/-- A successful copy of the fieldless reply carrying `body`. -/
private def fieldlessCopy (body : Option Bytes) : Arrival :=
  let a : Response :=
    ⟨1, 0, namedServer, namedClient, 100, .cs4, some (RawCode.ofUCode .ok), body, none⟩
  let c : ResponseCopy := ⟨5, a, .header, some 20, some 40⟩
  ⟨c, ⟨diagnosticRequest, 0, 40, c, passes, .ordinary .ok⟩⟩

/-- Observable result of the fieldless trace under codec `c` when a copy carrying `body` arrives:
the queued reply bodies, the caller's delivery at 40 and the counted refusals. -/
def fieldlessObserved (c : UPProtocol.Basics.StatusCodec) (body : Option Bytes) :
    List (Option Bytes) × Option Delivery × List UCode :=
  let q := fieldlessQueue c
  let m := step q 40 (.deliver false 0 1 (fieldlessCopy body))
  (q.replies.map (·.response.body), readAt m 40, m.refusals)

/-- `OPT1B-R2-1`. A codec whose fieldless message is nonempty is respected end to end: the
provider queues exactly `framedEmpty`, the caller receives it as a present OK payload, and the
zero-length body or an absent body is refused as a substitution of the queued reply. -/
theorem fieldless_framed_codec_delivered :
    fieldlessObserved framedCodec (some framedEmpty) =
      ([some framedEmpty], some { code := 0, bytes := some framedEmpty }, []) ∧
    fieldlessObserved framedCodec (some []) = ([some framedEmpty], none, [.failedPrecondition]) ∧
    fieldlessObserved framedCodec none = ([some framedEmpty], none, [.failedPrecondition]) := by
  decide +kernel

/-! ## W0C-HAMMERFIX-A1 `H1-07`: a held handle keeps its slot -/

/-- Reuse needs a terminal outcome, released resources, and a handle the caller gave up by
dropping it or abandoning the call; a forgotten handle never gives it up
(`req~sdk-owned-frame-async-kept-forgotten-slot-not-reused~1`). -/
theorem available_iff (s : Slot) :
    available s = true ↔ s.outcome.isSome = true ∧ s.owned = [] ∧ s.forgotten = false ∧
      (s.dropped = true ∨ s.outcome = some .abandoned) := by
  simp [available, handleGivenUp, and_assoc]

/-- Observing and cleaning up a delivered call whose handle is still held never frees its slot. -/
theorem observed_cleanup_keeps_slot (s : Slot) (d : Delivery) (p : Pass)
    (hOut : s.outcome = some (.delivered d)) (hk : s.dropped = false) :
    available (retired (retired s (.delivered d) .observe) (.delivered d) (.cleanup p)) =
      false := by
  cases hf : s.forgotten <;> simp [retired, release, available, handleGivenUp, hOut, hk, hf]

/-- While a delivered call's handle is held, a new invocation on that slot is refused with
`ResourceExhausted` and overwrites nothing. -/
theorem invoke_refused_while_handle_held (m : System) (now : Nat) (i : Bool) (args : Invocation)
    (s : Slot) (d : Delivery) (hn : m.now ≤ now) (hs : m.slots i = some s)
    (hOut : s.outcome = some (.delivered d)) (hk : s.dropped = false) :
    step m now (.invoke i args) = refuse (closeAllDue m now) .resourceExhausted := by
  simp [step, closeAllDue, hs, closeIfExpired, hOut, available, handleGivenUp, hk,
    Nat.not_lt.mpr hn]

namespace HammerFixA1

private def inv1 : Invocation :=
  { source := ⟨"client", 1, 1, 1, 0⟩, method := ⟨"server", 2, 1, 1, 1⟩, micros := 10000
    payload := some [1], protectedRoute := false }
private def inv2 : Invocation := { inv1 with payload := some [2] }
private def answer (r : Request) : Arrival :=
  let resp : Response := ⟨1, r.id, r.method, r.source, 10, .cs4, some 0, some [9], none⟩
  let copy : ResponseCopy := ⟨0, resp, .plain, some 101, some 102⟩
  { packet := copy
    evidence := { request := r, tenure := 0, sample := 102, checked := copy
                  gates := ⟨true, true, true, true⟩, wire := .plainChecked } }
private def allPass : Pass := { ready := [.request, .result, .callback] }

/-- `H1-07` regression on the Hammer-1 trace: after observe and cleanup with the handle still
held the slot is not available, so the second invoke is refused with `ResourceExhausted` and
tenure 0 survives. -/
theorem h1_07_held_handle_regression :
    let m0 := step {} 100 (.invoke false inv1)
    let m1 := step m0 100 (.act false 0 (.submit .ok))
    let r0 := ((m1.slots false).bind Slot.request).getD
      ⟨0, 100, inv1.method, inv1.source, 10, .cs4, some [1], false, false⟩
    let m2 := step m1 102 (.act false 0 (.response (answer r0)))
    let m3 := step m2 103 (.act false 0 .observe)
    let m4 := step m3 103 (.act false 0 (.cleanup allPass))
    let m5 := step m4 104 (.invoke false inv2)
    (m4.slots false).map (fun s => (s.tenure, s.dropped, s.observed.isSome, available s)) =
      some (0, false, true, false) ∧
    (m5.slots false).map (fun s => s.tenure) = some 0 ∧
    m5.refusals = [.resourceExhausted] := by
  decide +kernel

/-- Control: once the caller gives the handle up after delivery, the slot is reused at once. -/
theorem h1_07_dropped_reuse_control :
    let m0 := step {} 100 (.invoke false inv1)
    let m1 := step m0 100 (.act false 0 (.submit .ok))
    let r0 := ((m1.slots false).bind Slot.request).getD
      ⟨0, 100, inv1.method, inv1.source, 10, .cs4, some [1], false, false⟩
    let m2 := step m1 102 (.act false 0 (.response (answer r0)))
    let m3 := step m2 103 (.act false 0 (.abandon allPass))
    let m4 := step m3 104 (.invoke false inv2)
    (m4.slots false).map (fun s => s.tenure) = some 1 ∧ m4.refusals = [] := by
  decide +kernel

end HammerFixA1

/-- `run` is `runFrom` the empty system. -/
theorem run_eq_runFrom (es : List (Nat × Event)) : run es = runFrom {} es := rfl

/-- Running a concatenated trace from `m` runs the suffix from the prefix's final system. -/
theorem runFrom_append (m : System) (xs ys : List (Nat × Event)) :
    runFrom m (xs ++ ys) = runFrom (runFrom m xs) ys := by
  simp only [runFrom, List.foldl_append]

end UPProtocol.Execution.Rpc
