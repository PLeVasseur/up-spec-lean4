import UPProtocol.Spec.Safety.RpcClock

/-! # Independent failures on the RPC boundary -/
namespace UPProtocol.Platform

/-- Monotonic rollback cannot hide a failed wall reading or erase a good one. -/
theorem rpc_rollback (m w : ClockSource) (held now : Nat) (r : ClockEvent)
    (h : sample? .monoMs m r.mono = some now) (back : now < held) :
    rpcSample r.installation r.event m w held r = ⟨none, sample? .unixMs w r.wall⟩ := by
  simp [rpcSample, Profile.Execution.Rpc.ClockSample.normalize, h, back]

end UPProtocol.Platform

namespace UPProtocol.Profile.Execution.Rpc

/-- Normalization cannot hide a wall-clock failure or manufacture wall time. -/
theorem normalized_wall (held : Nat) (s : ClockSample) :
    (ClockSample.normalize held s).wall = s.wall := rfl

/-- Replaying the same sample cannot turn a rejected reading into a valid reading. -/
theorem normalized_twice (held : Nat) (s : ClockSample) :
    ClockSample.normalize held (ClockSample.normalize held s) =
      ClockSample.normalize held s := by
  simp [ClockSample.normalize, Option.filter_filter]

end UPProtocol.Profile.Execution.Rpc
