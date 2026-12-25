import UPProtocol.Spec.Platform.Clock
import UPProtocol.Spec.Profile.Execution.Clock

/-! # Project a single platform event into the existing RPC policy -/
namespace UPProtocol.Platform

/-- Refuse a mixed event before normalizing monotonic rollback independently of wall time. -/
def rpcSample (installation event : Nat) (mono wall : ClockSource) (held : Nat)
    (r : ClockEvent) : Profile.Execution.Rpc.ClockSample :=
  if r.installation = installation ∧ r.event = event then
    Profile.Execution.Rpc.ClockSample.normalize held
      ⟨sample? .monoMs mono r.mono, sample? .unixMs wall r.wall⟩
  else ⟨none, none⟩

end UPProtocol.Platform
