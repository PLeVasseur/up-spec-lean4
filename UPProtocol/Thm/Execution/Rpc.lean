import UPProtocol.Spec.Execution.Rpc

/-!
# Caller decisions, registrations and per-owner conservation

## Main theorems
 `terminal_trace` proves decision stability. `owner_once` counts actual releases by
identity. `cumulative_cleanup` spans arbitrarily many disjoint opportunities.

## up-spec References
* up-l2/api.adoc:303-483 and basics/error_model.adoc:112-183
* basics/uattributes.adoc:509-580,642-790
* up-l2/execution/notifications-abandonment-and-timers.adoc:49-128,269-390,521-587,660-682
* up-l2/streamer/loss-accounting-and-rpc-errors.adoc:469-484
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

/-- Every provider success has a fresh response id, correlation and present result. -/
theorem provider_result (r : Request) (k : ResultType) (b : Bytes) :
    ∃ a, answer r k (.success b) = some a ∧ a.id ≠ r.id ∧ a.reqid = r.id ∧
      a.source = r.method ∧ a.sink = r.source ∧ a.ttl = r.ttl ∧ a.priority = r.priority ∧
      a.body = some (if k == .empty then [] else b) := by
  simp [answer]
  omega

/-- Optional provider diagnostics agree with the error code and survive consumer extraction. -/
theorem diagnostics (r : Request) (k : ResultType) (d : Status) (bad : d.code ≠ .ok) :
    (answer r k (.failure d true)).map consume =
      some ⟨d.code, some (Proto.status d), some d⟩ := by
  simp [answer, bad, consume]

/-- Absent commstatus is normalized to OK, retaining optional bytes. -/
theorem absent_status (a : Response) (h : a.code = none) :
    consume a = ⟨.ok, a.body, none⟩ := by simp [consume, h]

/-- Timely correlated and admitted responses complete an active submitted request. -/
theorem timely (s : Slot) (r : Request) (a : Response)
    (sent : s.sent = true) (tie : s.now ≤ r.start + r.ttl)
    (matchId : correlated r a = true) (admitted : r.protectedRoute = true →
      a.protectedReply = true) :
    (progress s r (some a)).outcome = some (.delivered (consume a)) := by
  simp [progress, sent, matchId, Nat.not_lt.mpr tie, finish]
  grind

/-- Decoded non-OK diagnostics survive any legal protobuf field order. -/
theorem decoded_error (a : Response) (d : Status) (b : Bytes) (parsed : a.parsed = some d)
    (body : a.body = some b) (code : a.code = some d.code) (bad : d.code ≠ .ok) :
    consume a = ⟨d.code, some b, some d⟩ := by
  simp [consume, parsed, body, code, bad]

private theorem recheck_time (s : Slot) : (recheck s).now = s.now := by
  unfold recheck
  split <;> first | rfl | split <;> rfl

/-- All deciding progress paths share timeout priority. A stale timer is not progress. -/
theorem next_progress_timeout (s : Slot) (r : Request) (t : Nat) (a : Action)
    (pending : s.outcome = none) (req : s.request = some r) (clock : s.now ≤ t)
    (late : r.start + r.ttl < t)
    (decides : match a with
      | .poll | .register _ | .notify | .peerDeath | .submit _ | .response _ => True
      | .fire n => s.reg.any (fun g => g.serial == n && g.armed) = true
      | _ => False) :
    (drive s s.tenure t a).outcome = some (.delivered { code := .deadlineExceeded }) := by
  cases a <;> simp_all [drive, Nat.not_lt.mpr clock, active, waitStep, progress,
    recheck_time, finish] <;> split <;> rfl

/-- Both public wait paths, including any replacement, have a live callback and timer
whenever they return pending. The same step consumes any pre-existing ready event. -/
theorem pending_covered (s : Slot) (r : Request) (t target : Nat)
    (live : s.outcome = none) (req : s.request = some r) (clock : s.now ≤ t)
    (a : Action) (wait : a = .poll ∨ a = .register target)
    (pending : (drive s s.tenure t a).outcome = none) :
    ∃ g, (drive s s.tenure t a).reg = some g ∧ g.armed = true ∧ g.serial = s.serial + 1 ∧
      (s.ready = true → (drive s s.tenure t a).wakes = s.wakes ++ [g.target]) := by
  rcases wait with rfl | rfl <;> cases ready : s.ready <;>
    simp [drive, live, req, Nat.not_lt.mpr clock, active, waitStep, recheck, ready,
      progress, finish] at pending ⊢ <;> grind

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
  · cases e <;> cases a <;> simp [h, retired, release] <;> split <;> rfl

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
      some (.delivered { code }) := by
  constructor
  · simp [active, first, Nat.not_lt.mpr live, bad, finish]
  · apply terminal_trace
    simp [active, first, Nat.not_lt.mpr live, bad, finish]

/-- Registration rechecks an event latched before the callback was installed. -/
theorem no_lost_wake (s : Slot) (r : Request) (id : Nat) (event : s.ready = true) :
    (active s r (.register id)).wakes = s.wakes ++ [id] := by
  simp [active, waitStep, recheck, event, progress]
  split <;> rfl

/-- A replaced timer cannot advance the current operation. -/
theorem old_timer (s : Slot) (r : Request) (g : Registration) (n : Nat)
    (current : s.reg = some g) (stale : n ≠ g.serial) :
    active s r (.fire n) = s := by simp [active, current, Ne.symm stale]

/-- Arming or replacing one registration cannot displace the other slot. -/
theorem isolation (m : System) (i : Bool) (n : Nat) (a : Action) :
    (act m i n a).slots (!i) = m.slots (!i) := by
  cases i <;> unfold act <;> split <;> rfl

/-- Lost handles retain charges and block reuse even if cleanup events arrive. -/
theorem lost_charged (s : Slot) (h : s.outcome = some .lost) (p : Pass)
    (held : s.owned ≠ []) (n t : Nat) :
    available (drive s n t (.cleanup p)) = false := by
  unfold drive
  split <;> simp [h, retired, available, held]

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
  unfold act
  split
  · exact ⟨rfl, rfl⟩
  · rename_i s _
    have same : (drive s n m.now (.abandon p)).sent = s.sent := by
      unfold drive
      split
      · rfl
      · cases s.outcome with
        | some e => cases e <;> rfl
        | none => cases s.request <;> rfl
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
    · rw [ended]
      cases a.2.2 <;> first | exact charge | exact (release_balance _ _ _).trans charge

/-- A rejected invocation has no submission edge, even if explicitly handed a send event. -/
theorem invalid_no_send (n id now : Nat) (i : Invocation)
    (bad : prepare id now i = .error .invalidArgument) :
    let s := beginCall n id now i
    (drive s n now (.submit .ok)).sent = false ∧ s.request = none := by
  simp [beginCall, bad, drive, retired]

/-- Explicit abandonment before submission leaves neither a pending call nor an outgoing send. -/
theorem pre_submit (s : Slot) (r : Request) (p : Pass) (unsent : s.sent = false) :
    let t := active s r (.abandon p)
    t.outcome = some .abandoned ∧ t.sent = false ∧ t.reg = none := by
  simp [active, finish, release, unsent]

/-- Timer delivery is an interface equation for ordinary progress on the same request. -/
theorem timer_progress (s : Slot) (r : Request) (g : Registration)
    (current : s.reg = some g) (armed : g.armed = true) :
    (active s r (.fire g.serial)).outcome = (active s r .poll).outcome := by
  cases ready : s.ready <;>
    simp [active, current, armed, waitStep, progress, recheck, ready] <;> split <;> rfl

/-- Successive cleanup events in the current tenure use the real retirement guard. -/
theorem drive_drain (s : Slot) (d : Delivery) (ps : List Pass)
    (accepted : s.outcome = some (.delivered d)) (disposed : s.dropped = true)
    (ready : ∀ o ∈ s.owned, ∃ p ∈ ps, p.canFree o) :
    (ps.foldl (fun x p => drive x x.tenure x.now (.cleanup p)) s).owned = [] := by
  have eq : ps.foldl (fun x p => drive x x.tenure x.now (.cleanup p)) s =
      ps.foldl release s := by
    clear ready
    induction ps generalizing s with
    | nil => rfl
    | cons p _ ih =>
      have step : drive s s.tenure s.now (.cleanup p) = release s p := by
        simp [drive, accepted, retired, disposed, release]
      rw [List.foldl_cons, step, List.foldl_cons]
      exact ih _ accepted disposed
  rw [eq]
  exact drain s ps ready

/-- Dropping a committed but unread value makes observation impossible and enables cleanup. -/
theorem drop_committed (s : Slot) (d : Delivery) (p : Pass)
    (accepted : s.outcome = some (.delivered d)) (unread : s.observed = none) :
    let t := drive s s.tenure s.now (.abandon p)
    t.dropped = true ∧ t.outcome = s.outcome ∧ t.owned = clean s.owned p ∧
      (drive t t.tenure t.now .observe).observed = none := by
  simp [drive, accepted, retired, release, unread]

/-- A submitted, correlated arrival wakes the installed target on this step. -/
theorem response_wakes (s : Slot) (r : Request) (a : Response) (g : Registration)
    (sent : s.sent = true) (matchId : correlated r a) (installed : s.reg = some g) :
    (active s r (.response a)).wakes = s.wakes ++ [g.target] := by
  simp [active, progress, recheck, sent, matchId, installed, finish]
  repeat' first | rfl | split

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
      · cases a.2.2 <;> simp [accepted, retired, gone, unread, release]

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
    · rw [ended]
      cases a.2.2 <;> simp only [retired] <;>
        first
        | rfl
        | exact release_balance _ _ o
        | split <;> first | rfl | exact release_balance _ _ o

end UPProtocol.Execution.Rpc
