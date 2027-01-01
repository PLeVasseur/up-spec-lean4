import UPProtocol.Spec.Safety.Deadlines

/-! # Rounding, aging, retry and commitment -/
namespace UPProtocol.Platform

/-- The ceiling is the unique positive representable millisecond covering the last nanosecond. -/
theorem duration_ceiling (n m : Nat) (h : durationMs n = some m) :
    0 < m ∧ m < 2^32 ∧ (m - 1) * 1000000 < n ∧ n ≤ m * 1000000 := by
  simp [durationMs] at h
  omega

/-- Refuse an expired arrival even if subtraction would saturate to zero. -/
theorem expired_arrival (w b : ClockSource) (u t : Reading) (created ttl skew now : Nat)
    (read : sample? .unixMs w u = some now) (expired : created + ttl < now) :
    anchor w b u t created ttl skew = none := by
  cases h : sample? .bootMs b t <;> simp [anchor, read, h, Nat.not_le.mpr expired, guard]

/-- A retry consumes the original budget on the same clock. -/
theorem retry_cutoff (d e : BootDeadline) (c : ClockSource) (r : Reading)
    (h : resumeCall d c r = some e) :
    e.expires = d.expires ∧ e.source = d.source ∧ c = d.source ∧ d.held ≤ e.held := by
  simp [resumeCall, guard, Option.bind_eq_some_iff, failure, Alternative.failure] at h
  obtain ⟨a, _, _, b, rfl⟩ := h
  exact ⟨rfl, rfl, a, b⟩

/-- Settlement records at most one terminal result. -/
theorem settled_once (x : Option Basics.UAttributes) (y : Option ReplyArrival)
    (wake : Bool) (g : Nat)
    (c : ClockSource) (r : Reading) :
    settleCall (.done x wake) g c r y = .done x wake := rfl

/-- Acceptance requires an admitted terminal observation and an eligible message. -/
theorem accepted_iff (a : ReplyArrival) :
    a.accepted ↔ a.kind = .terminal true ∧ a.admitted ∧
      Basics.Rpc.preRoute ⟨some a.attributes, a.payload⟩ a.wall false true = .ok := by
  simp [ReplyArrival.accepted]

/-- No recovered sample can undo a required clock failure. -/
theorem failed_read (g : Nat) (q : Basics.UAttributes) (c : ClockSource) (r : Reading)
    (d : BootDeadline) (failed : resumeCall d c r = none) (reply : Option ReplyArrival)
    (selected : reply.all (fun a => Basics.Rpc.clientKey q a.attributes)) :
    settleCall (.pending g q d) g c r reply = .done none true := by
  cases reply <;> simp_all [settleCall]

/-- A committed matching answer has priority over a simultaneous timer. -/
theorem committed_tie (q : Basics.UAttributes) (a : ReplyArrival) (g : Nat)
    (c : ClockSource) (r : Reading) (d t : BootDeadline) (sample : resumeCall d c r = some t)
    (tie : t.held = t.expires) (key : Basics.Rpc.clientKey q a.attributes) (ok : a.accepted) :
    settleCall (.pending g q d) g c r (some a) = .done (some a.attributes) true := by
  simp [settleCall, sample, tie, key, ok]

/-- Without an accepted answer, equality leaves a later event at that same instant eligible. -/
theorem idle_tie (q : Basics.UAttributes) (g : Nat) (c : ClockSource) (r : Reading)
    (d t : BootDeadline) (sample : resumeCall d c r = some t) (tie : t.held = t.expires) :
    settleCall (.pending g q d) g c r none = .pending g q t := by
  simp [settleCall, sample, tie]

end UPProtocol.Platform

namespace UPProtocol.Platform

theorem wait_cutoff (s : Safety.WaitSetup) (d : BootDeadline) (w : AdmittedWait)
    (opened : bootWait s d = some w) :
    w.domain = .bootMs ∧ w.loop.deadline = d.expires := by
  unfold bootWait openWait at opened
  split at opened
  · rename_i inTime
    split at opened
    · simp [Safety.admitWait] at opened
      rw [← opened.2]
      exact ⟨rfl, Nat.add_sub_of_le inTime⟩
    · contradiction
  · contradiction

theorem peer_isolation (p : Pending) (peer : String × Nat) (g : Nat)
    (a : ReplyArrival) (c : ClockSource) (r : Reading) (bad : peer ≠ p.peer) :
    commitResponse p peer g a c r = p := by
  cases h : p.state <;> simp [commitResponse, h, bad]

theorem demux_cardinality (ps : List Pending) (peer : String × Nat) (g : Nat)
    (a : ReplyArrival) (c : ClockSource) (r : Reading) :
    (demux ps peer g a c r).length = ps.length := by
  simp only [demux]
  split <;> simp

theorem call_wake_debt (p : Pending) (a : Option Basics.UAttributes)
    (h : p.state = .done a true) : retireCall p false = some p := by simp [retireCall, h]

end UPProtocol.Platform
