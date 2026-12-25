import UPProtocol.Spec.Prelude

/-! # RPC clock samples independent of response serialization -/
namespace UPProtocol.Profile.Execution.Rpc

/-! ## Clock samples -/

/-- Dual clock sample separating monotonic time from wall time.
`wall = none` represents a failed required wall-clock read (expiring pending RPC calls);
`mono = none` represents a failed monotonic read. An ordinary wall-clock adjustment is never
reinterpreted as monotonic rollback. A raw monotonic value below the last valid reading is a
failed monotonic read, made explicit by `ClockSample.normalize`. -/
structure ClockSample where
  /-- Monotonic clock reading (`none` = monotonic read failure, including rollback). -/
  mono : Option Nat
  /-- Wall clock reading (`none` = wall clock unreadable/unavailable). -/
  wall : Option Nat
  deriving DecidableEq, Repr

/-- Convenience constructor when both clocks read the same valid millisecond sample. -/
def ClockSample.both (t : Nat) : ClockSample := ⟨some t, some t⟩

/-- Convenience constructor when wall clock reading fails while monotonic clock is valid. -/
def ClockSample.wallFailed (monoMs : Nat) : ClockSample := ⟨some monoMs, none⟩

/-- A sample is well-formed against the last valid monotonic reading `monoNow` when its monotonic
value, if any, does not step back. -/
def ClockSample.wellFormed (monoNow : Nat) (clk : ClockSample) : Bool :=
  clk.mono.all (monoNow ≤ ·)

/-- Checked sample constructor: a monotonic value that steps back below `monoNow` is a failed
monotonic read (`mono = none`, `req~ssr-clock-failure-expired~1`); the wall read is kept
unchanged, so a failed wall read is never hidden by a monotonic anomaly. -/
def ClockSample.normalize (monoNow : Nat) (clk : ClockSample) : ClockSample :=
  { clk with mono := clk.mono.filter (monoNow ≤ ·) }

end UPProtocol.Profile.Execution.Rpc
