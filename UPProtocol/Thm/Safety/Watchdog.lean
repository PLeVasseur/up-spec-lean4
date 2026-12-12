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

end UPProtocol.Safety
