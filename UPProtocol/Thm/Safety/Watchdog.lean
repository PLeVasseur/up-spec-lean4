import UPProtocol.Spec.Safety.Watchdog

/-!
# Interrupted access safety

## Main definitions
`rateContract` applies to the observed event stream.

## Main theorems
`reuse_within_window` and `stalled_trace` link arithmetic to interrupted operations.

## up-spec References
* safety/elements/up-rust/assumptions-of-use/timing-watchdogs-and-monitors.adoc
  `aou~seooc-narrowed-watchdog-call-slot-bound~1`, `aou~seooc-watchdog-reaction~1`
  `aou~seooc-narrowed-watchdog-peer-entry-bound~1`
-/

namespace UPProtocol.Safety

/-- Every entry stays below its own modulus during a watchdog-sized interruption. -/
theorem reuse_within_window (events : List (Nat × Entry)) (rate : Entry → Nat)
    (period start stop : Nat) (key : Entry) (bounded : rateContract events rate)
    (fit : ∀ k, period * rate k < k.window) (short : stop ≤ start + period) :
    reuses events key start stop < key.window := by
  exact Nat.lt_of_le_of_lt (Nat.le_trans (bounded key start stop)
    (Nat.mul_le_mul_right _ (by omega : stop - start ≤ period))) (fit key)

/-- A late access itself raises the alarm before any unobserved resume. -/
theorem detects_stall (s : ThreadState) (period stamp token : Nat)
    (h : s.last + period < stamp) :
    supervise period stamp s (.access token) = ({ s with stalled := true }, false) := by
  simp [supervise, h, show ¬stamp < s.last by omega]

/-- Every action in a restart-free suffix after a stall preserves the denial. -/
theorem stalled_trace (s : ThreadState) (period : Nat) (xs : List (Nat × Supervision))
    (blocked : s.stalled = true) (noReset : ∀ e ∈ xs, e.2 ≠ .restart) :
    xs.foldl (fun state e => supervise period e.1 state.1 e.2) (s, false) = (s, false) := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    have h : e.2 ≠ .restart := noReset e (by simp)
    have step : supervise period e.1 s e.2 = (s, false) := by
      cases s
      cases op : e.2 <;> simp_all [supervise]
    simp only [List.foldl_cons, step]
    exact ih (fun a ha => noReset a (by simp [ha]))

/-- The computed watchdog admission protects both object families over every short interval. -/
theorem admitted_reuse (events : List (Nat × Entry)) (rates : Rates)
    (period start stop : Nat) (key : Entry) (bounds : rateContract events (rateFor rates))
    (ready : watchdogReady period rates = true) (duration : stop ≤ start + period) :
    reuses events key start stop < key.window := by
  apply reuse_within_window events (rateFor rates) period start stop key bounds _ duration
  simp [watchdogReady] at ready
  intro k
  cases k with
  | call _ => exact ready.2.1
  | peer _ => exact ready.2.2

-- ============================================================================
-- SPW-3: Universal branch and boundary theorems for Entry.window, supervise, rateFor
-- ============================================================================

/-- Every call-slot entry has generation window `2^28`. -/
theorem entry_window_call (slot : Nat) : Entry.window (.call slot) = 2^28 := rfl

/-- Every peer-table entry has generation window `2^22`. -/
theorem entry_window_peer (idx : Nat) : Entry.window (.peer idx) = 2^22 := rfl

/-- Every monitored entry has a strictly positive generation window. -/
theorem entry_window_pos (e : Entry) : 0 < Entry.window e := by
  cases e <;> simp [Entry.window]

/-- Every peer entry has a strictly narrower window than every call slot. -/
theorem entry_window_peer_lt_call (slot idx : Nat) :
    Entry.window (.peer idx) < Entry.window (.call slot) := by
  simp [Entry.window]

/-- A regressive timestamp (`stamp < s.last`) leaves state unchanged and denies access. -/
theorem supervise_regressive_clock (period stamp : Nat) (s : ThreadState) (op : Supervision)
    (h : stamp < s.last) :
    supervise period stamp s op = (s, false) := by
  simp [supervise, h]

/-- At or after `s.last`, `.restart` increments epoch, updates `last`, clears `stalled`, and
returns `false`. -/
theorem supervise_restart (period stamp : Nat) (s : ThreadState) (h : s.last ≤ stamp) :
    supervise period stamp s .restart = (⟨s.epoch + 1, stamp, false⟩, false) := by
  have hlt : ¬stamp < s.last := by omega
  simp [supervise, hlt]

/-- Once stalled, every non-restart operation at `s.last ≤ stamp` remains stalled and denied. -/
theorem supervise_stalled_nonrestart (period stamp : Nat) (s : ThreadState) (op : Supervision)
    (h : s.last ≤ stamp) (hst : s.stalled = true) (hnr : op ≠ .restart) :
    supervise period stamp s op = ({ s with stalled := true }, false) := by
  have hlt : ¬stamp < s.last := by omega
  cases op with
  | restart => exact absurd rfl hnr
  | observe => simp [supervise, hlt, hst]
  | access _ => simp [supervise, hlt, hst]

/-- Exact deadline boundary (`stamp = s.last + period`): a matching-epoch access on an unstalled
thread succeeds and renews `last`. -/
theorem supervise_access_exact_deadline (period : Nat) (s : ThreadState)
    (hst : s.stalled = false) :
    supervise period (s.last + period) s (.access s.epoch) =
      ({ s with last := s.last + period }, true) := by
  have hlt : ¬s.last + period < s.last := by omega
  simp [supervise, hlt, hst]

/-- Exact one-tick-past-deadline boundary (`stamp = s.last + period + 1`): any access triggers a
stall and returns `false`. -/
theorem supervise_access_past_deadline (period : Nat) (s : ThreadState) (epoch : Nat) :
    supervise period (s.last + period + 1) s (.access epoch) =
      ({ s with stalled := true }, false) := by
  have hlt : ¬s.last + period + 1 < s.last := by omega
  have hgt : s.last + period < s.last + period + 1 := by omega
  simp [supervise, hlt, hgt]

/-- A timely access with a mismatched epoch leaves state unchanged and returns `false`. -/
theorem supervise_access_wrong_epoch (period stamp epoch : Nat) (s : ThreadState)
    (hlo : s.last ≤ stamp) (hhi : stamp ≤ s.last + period) (hst : s.stalled = false)
    (hne : epoch ≠ s.epoch) :
    supervise period stamp s (.access epoch) = (s, false) := by
  have h1 : ¬stamp < s.last := by omega
  have h2 : ¬s.last + period < stamp := by omega
  simp [supervise, h1, h2, hst, hne]

/-- Timely `.observe` never renews `last` and returns `false`. -/
theorem supervise_observe_no_renewal (period stamp : Nat) (s : ThreadState)
    (hlo : s.last ≤ stamp) (hhi : stamp ≤ s.last + period) (hst : s.stalled = false) :
    supervise period stamp s .observe = (s, false) := by
  have h1 : ¬stamp < s.last := by omega
  have h2 : ¬s.last + period < stamp := by omega
  simp [supervise, h1, h2, hst]

/-- `rateFor` selects `rates.call` for every call-slot entry. -/
theorem rateFor_call (rates : Rates) (slot : Nat) :
    rateFor rates (.call slot) = rates.call := rfl

/-- `rateFor` selects `rates.peer` for every peer-table entry. -/
theorem rateFor_peer (rates : Rates) (idx : Nat) :
    rateFor rates (.peer idx) = rates.peer := rfl

/-- Call-slot reuse rates are uniform across all call-slot indices. -/
theorem rateFor_call_independent_of_slot (rates : Rates) (a b : Nat) :
    rateFor rates (.call a) = rateFor rates (.call b) := rfl

/-- Peer-entry reuse rates are uniform across all peer-table indices. -/
theorem rateFor_peer_independent_of_index (rates : Rates) (a b : Nat) :
    rateFor rates (.peer a) = rateFor rates (.peer b) := rfl

end UPProtocol.Safety
