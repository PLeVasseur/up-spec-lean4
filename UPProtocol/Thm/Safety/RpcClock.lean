import UPProtocol.Spec.Safety.RpcClock

/-! # Independent failures on the RPC boundary -/
namespace UPProtocol.Platform

/-- Monotonic rollback cannot hide a failed wall reading or erase a good one. -/
theorem rpc_rollback (m w : ClockSource) (held now : Nat) (r : ClockEvent)
    (h : sample? .monoMs m r.mono = some now) (back : now < held) :
    rpcSample r.installation r.event m w held r = ⟨none, sample? .unixMs w r.wall⟩ := by
  simp [rpcSample, Profile.Execution.Rpc.ClockSample.normalize, h, back]

end UPProtocol.Platform
