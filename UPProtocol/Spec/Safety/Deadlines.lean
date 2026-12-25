import UPProtocol.Spec.Platform.Clock
import UPProtocol.Spec.Basics.Rpc

/-! # A single deadline for all attempts of a received call -/
namespace UPProtocol.Platform

/-- One positive duration rounded up once at the public boundary. -/
def durationMs (ns : Nat) : Option Nat :=
  let ms := (ns + 999999) / 1000000
  if 0 < ms ∧ ms < 2^32 then some ms else none

/-- The clock incarnation and absolute cutoff travel with the pending call. -/
structure BootDeadline where
  /-- Suspend-inclusive clock at admission. -/
  source : ClockSource
  /-- Last valid elapsed sample. -/
  held : Nat
  /-- Inclusive cutoff. -/
  expires : Nat
  deriving DecidableEq

/-- Validate the entire arrival before subtracting. Clock skew cannot enlarge the budget. -/
def anchor (wall boot : ClockSource) (utc elapsed : Reading) (created ttl skew : Nat) :
    Option BootDeadline := do
  let w ← sample? .unixMs wall utc
  let b ← sample? .bootMs boot elapsed
  let endTime := created + ttl
  guard (0 < ttl ∧ ttl < 2^32 ∧ created < 2^48 ∧ endTime < 2^64 ∧
    created ≤ w + skew ∧ w ≤ endTime)
  let budget := min ttl (endTime - w)
  guard (budget ≤ boot.scale.maxDuration ∧ b + budget ≤ boot.maxReading ∧ b + budget < 2^64)
  return ⟨boot, b, b + budget⟩

/-- No usable sample on failure, rollback or reboot. No retry can move the cutoff. -/
def resumeCall (d : BootDeadline) (current : ClockSource) (r : Reading) :
    Option BootDeadline := do
  guard (current = d.source)
  let now ← sample? .bootMs current r
  guard (d.held ≤ now)
  return { d with held := now }

/-- One terminal result, with notification owed until the owner records its delivery. -/
inductive CallState where
  /-- Exact generation, request and remaining time. -/
  | pending (generation : Nat) (request : Basics.UAttributes) (deadline : BootDeadline)
  /-- A missing reply denotes terminal timeout. -/
  | done (reply : Option Basics.UAttributes) (wake : Bool)
  deriving DecidableEq

/-- Receive evidence for this exact candidate, independent of provider issuance duties. -/
structure ReplyArrival where
  /-- Correlation and message metadata. -/
  attributes : Basics.UAttributes
  /-- Actual body, including absent versus present empty. -/
  payload : Option Basics.Bytes
  /-- Arrival wall clock for message eligibility, separate from the invocation clock. -/
  wall : Nat
  /-- Advisory, provisional or terminal with explicit caller acceptance. -/
  kind : Basics.Rpc.Arrival
  /-- The applicable receive policy admitted this frame. -/
  admitted : Bool

/-- A terminal response must independently pass the receive checks, including its own TTL. -/
def ReplyArrival.accepted (a : ReplyArrival) : Bool :=
  decide (a.kind = .terminal true ∧ a.admitted ∧
    Basics.Rpc.preRoute ⟨some a.attributes, a.payload⟩ a.wall false true = .ok)

/-- Settle a selected call. An idle tick is a required read. An unrelated reply is inert.
A held event can consume time, but the inclusive cutoff remains open until strictly past. -/
def settleCall (s : CallState) (generation : Nat) (c : ClockSource) (r : Reading)
    (reply : Option ReplyArrival) : CallState :=
  match s with
  | .done .. => s
  | .pending g q d =>
    if g != generation || reply.any (fun a => !Basics.Rpc.clientKey q a.attributes) then s
    else match resumeCall d c r with
      | none => .done none true
      | some t =>
        if t.expires < t.held then .done none true
        else if reply.any ReplyArrival.accepted then .done (reply.map (·.attributes)) true
        else .pending g q t

/-- Reopen only the residual boot budget, never the original duration. -/
def bootWait (s : Safety.WaitSetup) (d : BootDeadline) : Option AdmittedWait :=
  if d.held ≤ d.expires then openWait s d.source .bootMs d.held (d.expires - d.held)
  else none

/-- The peer binding includes its authenticated incarnation. -/
structure Pending where
  /-- Authenticated issuer of responses. -/
  peer : String × Nat
  /-- Local slot incarnation. -/
  generation : Nat
  /-- Original request. -/
  request : Basics.UAttributes
  /-- Pending call or irreversible result. -/
  state : CallState
  deriving DecidableEq

/-- Receive-side correlation uses the reversed endpoint key, not provider copy duties.
An unrelated event never changes the selected slot's clock or terminal state. -/
def commitResponse (p : Pending) (peer : String × Nat) (g : Nat)
    (a : ReplyArrival) (c : ClockSource) (r : Reading) : Pending :=
  match p.state with
  | .done .. => p
  | .pending gen q _ =>
    if peer ≠ p.peer ∨ g ≠ p.generation ∨ gen ≠ g ∨ q ≠ p.request ∨
        ¬Basics.Rpc.clientKey q a.attributes then p
    else { p with state := settleCall p.state g c r (some a) }

/-- Only a uniquely selected call can receive a completion. Late and untied frames are
returned by the caller, separately from any logical handoff. -/
def demux (ps : List Pending) (peer : String × Nat) (g : Nat)
    (a : ReplyArrival) (c : ClockSource) (r : Reading) : List Pending :=
  let matchesKey := fun p : Pending =>
    p.peer == peer && p.generation == g && Basics.Rpc.clientKey p.request a.attributes
  if (ps.filter matchesKey).length = 1 then ps.map (commitResponse · peer g a c r)
  else ps

/-- A completed call cannot be removed until its waiter has been notified. -/
def retireCall (p : Pending) (woken : Bool) : Option Pending :=
  match p.state with
  | .done _ owed => if owed && !woken then some p else none
  | .pending .. => some p

end UPProtocol.Platform
