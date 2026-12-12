import UPProtocol.Spec.Execution.Streamer

/-!
# Reverse routing, transfer and gate races

## Main theorems
 `unreserved_loss` binds the report to the real journal. The small traces below
exercise competing precedence rules, absent messages and in-progress submissions.

## up-spec References
* up-l2/dispatchers/README.adoc:107-196,313-345,402-441
* up-l2/streamer/loss-accounting-and-rpc-errors.adoc:75-105,193-253,395-439,460-608
* up-l2/streamer/workers-and-route-gates.adoc:390-504
* up-l2/streamer/egress-metadata-and-invariants.adoc:127-199,520-652
* up-l2/streamer/per-frame-checks-and-filters.adoc:302-303,700-736
-/

namespace UPProtocol.Execution.Streamer

/-- A checked transfer preserves the carrier and uses at most one copy with no decoding. -/
theorem copy_bound (r : Route) (f : Frame) :
    (transfer r f).frame = f ∧ (transfer r f).copies ≤ 1 ∧
    (transfer r f).layout = r.outputLayout ∧ (transfer r f).decoded = false := by
  simp [transfer]
  split <;> decide

/-- The dispatcher profile gives known expiry priority over both gates and filters. -/
theorem expiry_first (r : Route) (g : Bool) (w : Option Nat) (f : Frame)
    (order : r.order = .dispatcher) (known : expiry f w = some .expired) :
    refusal r g w f = some .expired := by simp [refusal, order, known]

/-- The gate profile gives the gated answer even on the intersection with expiry. -/
theorem gate_first (r : Route) (w : Option Nat) (f : Frame) (order : r.order = .gate) :
    refusal r true w f = some .gated := by simp [refusal, order]

/-- Without serialized data a deployment filter cannot reject the carrier. -/
theorem absent_bypasses (r : Route) (id : Nat) :
    checkPayload r .absent ≠ some (.encoding id) := by simp [checkPayload]

/-- A recorded primitive count cannot be repeated by the worker, even with another cause. -/
theorem no_recount (r : Route) (s : State) (i : Nat) (f : Option Frame)
    (x : Final) (old : s.journal i = some x) (c : Cause) (v : Reverse) :
    account r s i f c .worker v = s := by simp [account, old]

/-- Every fresh unreserved request loss records exactly one skip, for any selected cause. -/
theorem unreserved_loss (r : Route) (s : State) (i : Nat) (f : Frame) (v : Reverse)
    (c : Cause) (owner : CounterOwner) (free : s.journal i = none)
    (request : f.kind = .request) (wrong : f.source ≠ r.source) :
    let t := account r s i (some f) c owner v
    rpc (t.journal i) = some .skipped ∧ t.busy = s.busy := by
  simp [rpc, account, settle, report, free, request, wrong]

/-- No malformed input can generate an RPC. -/
theorem malformed_never_answers (r : Route) (s : State) (i : Nat) (v : Reverse)
    (free : s.journal i = none) :
    rpc ((account r s i none .malformed .worker v).journal i) = none := by
  simp [account, settle, rpc, free]

/-- A valid free reverse slot is acquired on success, with all correlated fields retained. -/
theorem acquired (r : Route) (s : State) (i : Nat) (f : Frame) (u : Uri)
    (c : Cause) (free : s.journal i = none) (available : s.busy = none)
    (request : f.kind = .request) (reserved : f.source = r.source)
    (src : r.source.reply = true) (sink : f.sink = some u) (method : u.method = true) :
    let t := account r s i (some f) c .worker {}
    let a : ErrorReply := ⟨(r.id, i), f.id, u, r.source, f.priority, f.ttl, code c⟩
    t.busy = some i ∧
      t.journal i = some (.discarded ⟨r.id, c, .worker, some ⟨some a, .sent⟩⟩) ∧
      (step r t none {} (.reverseDone i)).busy = none := by
  simp [account, settle, report, free, available, request, reserved, src, sink, method, step]

/-- Interlocking makes the closed return observationally equivalent to worker-side drop. -/
theorem closed_return (r : Route) (s : State) (i : Nat) (t : Ticket) (w : Option Nat)
    (a : Return) (v : Reverse) (invoked : t.stage = .invoked) (closed : s.gate.isSome) :
    returned r s i t w a true v =
      drop r s i ((refusal r true w t.frame).getD .gated) v := by
  simp [returned, invoked, closed]

/-- Open successful return is exactly one physical handoff and its serialized transfer. -/
theorem commit (r : Route) (s : State) (i : Nat) (t : Ticket) (w : Option Nat) (v : Reverse)
    (invoked : t.stage = .invoked) (openGate : s.gate = none) (fresh : s.journal i = none) :
    let u := returned r s i t w .success true v
    u.journal i = some (.forwarded (transfer r t.frame)) ∧ u.physical = s.physical ++ [i] ∧
      u.pending i = none := by
  simp [returned, invoked, openGate, settle, fresh]

private def src : Uri := ⟨"a", 10, 1, 1, 0⟩
private def r : Route := { id := 4, source := src }
private def f : Frame :=
  { id := ⟨28672, 9223372036854775808⟩, kind := .request, source := src,
    sink := some ⟨"b", 5, 1, 1, 1⟩, ttl := 2 }
private def take : Input := { event := .receiveFrame (.message f) .available .worker }
private def beginSend : Input := { event := .start 0 }
private def fail : Input := { event := .finish 0 (.failure .unavailable) true }
private def close : Input := { event := .close .disabled }

/-- Known expiry on a gated request requires distinct codes in the two readings. -/
theorem competing_codes :
    (refusal r true (some 3) f).map code = some .deadlineExceeded ∧
    (refusal { r with order := .gate } true (some 3) f).map code = some .unavailable ∧
    (run r [close, { take with wall := some 3 }]).busy = some 0 := by decide

/-- A live last retry with spare retention has no literal discard justification. -/
theorem final_retry :
    let es := [take, beginSend, fail, beginSend, fail]
    (run r es).pending 0 = some ⟨f, 0, .conflict .exhausted⟩ ∧
    (run r es).journal 0 = none ∧
    rpc ((run { r with amended := true } es).journal 0) = some .sent := by decide

/-- No-message admission records the primitive fault, with neither RPC nor reverse charge. -/
theorem malformed_table :
    let s := run r [{ event := .receiveFrame .malformed .available .primitive }]
    s.journal 0 = some (.discarded ⟨4, .malformed, .primitive, none⟩) ∧ s.busy = none := by
  decide

/-- An outstanding submit can transfer physically after closure without an interlock. -/
theorem overlap :
    let es := [take, beginSend, close, { event := .drain 0 }]
    (run r es).released = [] ∧
    (run r (es ++ [{ event := .finish 0 .success false }])).physical = [0] ∧
    (run r (es ++ [{ event := .finish 0 .success true }])).physical = [] := by decide

/-- One logical commit does not imply at-most-once delivery under lost acknowledgments. -/
theorem duplicate_physical :
    let s := run r [take, beginSend, { event := .finish 0 .ackLost false },
      beginSend, { event := .finish 0 .success false }]
    s.physical = [0, 0] ∧ s.journal 0 = some (.forwarded (transfer r f)) := by decide

/-- The first gate sweep consumes the only reverse slot. The second skip is still counted. -/
theorem sweep_occupancy :
    let parkOne := { take with event := .receiveFrame (.message f) .full .worker }
    let s := run r [parkOne, parkOne, close, { event := .drain 0 }, { event := .drain 1 }]
    rpc (s.journal 0) = some .sent ∧ rpc (s.journal 1) = some .skipped ∧
    counter s .gated = 2 ∧ s.parked = [] := by decide

/-- The conversion implementation refines the separate observed-carrier predicate. -/
theorem transfer_faithful (route : Route) (input : Frame) :
    faithful route input (transfer route input) = true := by
  simp [faithful, transfer]

/-- Corrupting the protected context violates carrier fidelity on every binding. -/
theorem context_required (route : Route) (input : Frame) (out : Transfer)
    (bad : out.frame.protection ≠ input.protection) : faithful route input out = false := by
  have ne : out.frame ≠ input := fun h => bad (congrArg Frame.protection h)
  simp [faithful, ne]

/-- At the accounting edge each actual RPC loss has exactly one terminal report. -/
theorem rpc_recorded (route : Route) (s : State) (i : Nat) (frame : Frame)
    (c : Cause) (who : CounterOwner) (rev : Reverse) (free : s.journal i = none)
    (kind : frame.kind = .request) :
    rpc ((account route s i (some frame) c who rev).journal i) =
      some (report route i frame c s.busy rev).outcome := by
  simp [account, settle, rpc, kind, free]

/-- One tie resolution is gate-first. A return just before it instead retains the commit. -/
theorem tie_order :
    let complete : Input := { event := .finish 0 .success true }
    (run r [take, beginSend, close, complete]).physical = [] ∧
    (run r [take, beginSend, complete, close]).journal 0 =
      some (.forwarded (transfer r f)) := by decide

/-- An independent per-frame limit can also compete with known expiry. -/
theorem check_order :
    let route := { r with maxPayload := 0, order := Order.check }
    let input := { f with payload := Payload.serialized 1 [3] }
    refusal route false (some 3) input = some .payload ∧
      refusal { route with order := .dispatcher } false (some 3) input = some .expired := by
  decide

end UPProtocol.Execution.Streamer
