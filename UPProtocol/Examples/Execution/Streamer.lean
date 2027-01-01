-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Thm.Execution.Streamer

/-!
# Executable ground tests and concrete regressions for `UPProtocol.Thm.Execution.Streamer`

Relocated from `UPProtocol.Thm.Execution.Streamer` so `UPProtocol/Thm/` holds strictly symbolic parameterized theorems.
-/

namespace UPProtocol

namespace Execution

/-- The wildcard host `"*"` is valid outside topic URIs. A zero `instanceId` fails validation.
The guards below check the 128-character host limit and bracketed IPv6 addresses. -/
theorem uri_boundary_cases :
    Uri.valid ⟨"*", 7, 1, 1, 32768⟩ = true ∧
    Uri.topic ⟨"*", 7, 1, 1, 32768⟩ = false ∧
    (Uri.checked "vcu.example" 7 0 1 32768).isNone = true ∧
    (Uri.checked "vcu.example" 7 1 1 32768).isSome = true := by decide

#guard validHost "[2001:db8::1]" = true

#guard validHost (String.ofList (List.replicate 128 'a')) = true

#guard validHost (String.ofList (List.replicate 129 'a')) = false

#guard Uri.topic ⟨String.ofList (List.replicate 128 'a'), 7, 1, 1, 32768⟩ = true

#guard Uri.topic ⟨String.ofList (List.replicate 129 'a'), 7, 1, 1, 32768⟩ = false

namespace Streamer

private def src : Uri := ⟨"a", 10, 1, 1, 0⟩

private def r : Route := { id := 4, source := src }

private def f : Frame :=
  { id := ⟨28672, 9223372036854775808⟩, kind := .request, source := src,
    sink := some ⟨"b", 5, 1, 1, 1⟩, ttl := 2 }

private def take : Input := { event := .receiveFrame (.message f) .available .worker }

private def beginSend : Input := { event := .start 0 }

private def fail : Input := { event := .finish 0 (.failure .unavailable) }

private def close : Input := { event := .close .disabled }

/-- The last permitted transient failure is terminal even with spare retention. -/
theorem final_retry :
    let s := run r [take, beginSend, fail, beginSend, fail]
    s.pending 0 = none ∧ counter s (.failed .unavailable) = 1 ∧
    rpc (s.journal 0) = some .sent := by decide

/-- Expiry detected at a failed return selects `.expired` (counted in `.expired`, NOT
send failure) and replies `DeadlineExceeded` on both open and closed routes. -/
theorem expired_failure :
    let stopped := run r [take, beginSend, { fail with wall := some 4 }]
    let refused := run r [{ take with wall := some 4 }]
    stopped.parked = [] ∧ counter stopped (.failed .unknown) = 0 ∧
      counter stopped .expired = 1 ∧ counter refused .expired = 1 ∧
      counter refused (.failed .unknown) = 0 ∧
      (match stopped.journal 0 with
       | some (.discarded l) => (l.rpc.bind Report.generated).map ErrorReply.status
       | _ => none) = some .deadlineExceeded := by decide

/-- No-message admission records the primitive fault, with neither RPC nor reverse charge. -/
theorem malformed_table :
    let s := run r [{ event := .receiveFrame .malformed .available .primitive }]
    s.journal 0 = some (.discarded ⟨4, .malformed, .primitive, none, none⟩) ∧ s.busy = none := by
  decide

/-- A closed gate changes an in-flight on-time format failure's reply to `Unavailable`, counted
once as a send failure. -/
theorem closed_failure :
    let es := [take, beginSend, close, { event := .finish 0 (.failure .invalidArgument) }]
    let s := run r es
    counter s (.failed .unknown) = 1 ∧ s.parked = [] ∧
      (match s.journal 0 with
       | some (.discarded l) => (l.rpc.bind Report.generated).map ErrorReply.status
       | _ => none) = some .unavailable := by decide

/-- On a default route, a lost acknowledgment maps to `.unknown` and is discarded rather than
blindly retried (`physical = [0]`), so a follow-up start/finish cannot duplicate physical delivery.
Only an explicit duplicate-tolerant opt-in route (`.unknown` in both `transient` and `eligible`)
retries after `.ackLost` and can witness `physical = [0, 0]` under one logical commit. -/
theorem duplicate_physical :
    let trace := [take, beginSend, { event := .finish 0 .ackLost },
      beginSend, { event := .finish 0 .success }]
    let safe := run r trace
    let optIn : Route := { r with transient := [.unavailable, .unknown],
                                  eligible := [.unavailable, .unknown] }
    let dup := run optIn trace
    safe.physical = [0] ∧ safe.pending 0 = none ∧ safe.parked = [] ∧
    (match safe.journal 0 with
     | some (.discarded l) =>
       l.cause = .failed .unknown ∧
       (l.rpc.bind Report.generated).map ErrorReply.status = some .unknown ∧
       l.failure = some ⟨.unknown, true, true, false, false, false⟩
     | _ => false) = true ∧
    dup.physical = [0, 0] ∧ dup.journal 0 = some (.forwarded (transfer optIn f)) := by decide

-- Default route never silently retries `.ackLost` or maps it to `.unavailable`.
#guard Return.failureStatus .ackLost == some .unknown &&
  Return.failureStatus .ackLost != some .unavailable

#guard
  let s := run r [take, beginSend, { event := .finish 0 .ackLost },
    beginSend, { event := .finish 0 .success }]
  s.physical == [0] && s.pending 0 == none &&
    (match s.journal 0 with
     | some (.discarded l) =>
       l.cause == .failed .unknown &&
         l.failure == some ⟨.unknown, true, true, false, false, false⟩
     | _ => false)

/-- The first gate sweep consumes the only reverse slot. The second skip is still counted. -/
theorem sweep_occupancy :
    let parkOne := { take with event := .receiveFrame (.message f) .full .worker }
    let s := run r [parkOne, parkOne, close, { event := .drain 0 }, { event := .drain 1 }]
    rpc (s.journal 0) = some .sent ∧ rpc (s.journal 1) = some .skipped ∧
    counter s .gated = 2 ∧ s.parked = [] := by decide

/-- A gate before submission blocks it. An in-flight successful return still commits. -/
theorem tie_order :
    let complete : Input := { event := .finish 0 .success }
    (run r [take, close, beginSend, complete]).physical = [] ∧
    (run r [take, beginSend, close, complete]).journal 0 =
      some (.forwarded (transfer r f)) := by decide

/-- At elapsed TTL + 2 even a gate and a filter together cannot displace expiry. -/
theorem simultaneous :
    let route := { r with encoding := some (3, []) }
    let input := { f with payload := Payload.serialized 1 [3] }
    let arrival : Input :=
      { event := .receiveFrame (.message input) .available .worker, wall := some 4 }
    let s := run route [close, arrival]
    refusal route true (some 4) input = some .expired ∧
      refusal route false (some 4) input = some .expired ∧
      counter s .expired = 1 ∧ counter s (.encoding 3) = 0 ∧ counter s .gated = 0 ∧
      (match s.journal 0 with
       | some (.discarded l) => (l.rpc.bind Report.generated).map ErrorReply.status
       | _ => none) = some .deadlineExceeded := by decide

/-- A timely-started submit whose `.success` returns late commits as forwarded with
zero loss and zero RPC error. -/
theorem handoff_clock :
    let late := run r [take, beginSend, { event := .finish 0 .success, wall := some 4 }]
    late.physical = [0] ∧ late.attemptsLog = [] ∧ rpc (late.journal 0) = none ∧
    counter late .expired = 0 ∧
    late.journal 0 = some (.forwarded (transfer r f)) ∧ late.busy = none := by decide

private def causeAndCode (s : State) : Option (Cause × Option UCode) :=
  match s.journal 0 with
  | some (.discarded d) => some (d.cause, (d.rpc.bind Report.generated).map ErrorReply.status)
  | _ => none

/--  (`clockGate`, `clockFilter`, `controlExpiry`):
unreadable wall clock (`wall = none`) on a positive-TTL request produces `.clock` (`Internal`)
BEFORE a closed gate (`Unavailable`) and BEFORE an encoding filter (`PermissionDenied`), while
expiry still beats both (`controlExpiry`). -/
theorem clock_beats_gate_and_filter :
    let rt : Route := { id := 1, source := src }
    let recvNoClock : Input := { event := .receiveFrame (.message f) .available .worker,
                                 wall := none }
    let recvExpired : Input := { event := .receiveFrame (.message f) .available .worker,
                                 wall := some 4 }
    causeAndCode (run rt [close, recvNoClock]) = some (.clock, some .internal) ∧
    refusal { rt with encoding := some (9, []) } false none
      { f with payload := .serialized 1 [1] } = some .clock ∧
    causeAndCode (run rt [close, recvExpired]) = some (.expired, some .deadlineExceeded) := by
  decide

/--  (`expiredOpen`, `expiredClosed`, `clockClosed`):
on failed submits (both open and closed routes), expiry produces `.expired` (`DeadlineExceeded`,
counter `.expired = 1`, send-failure counter `0`), and unreadable clock produces `.clock`
(`Internal`), preempting the closed-gate `.gatedFailed` override. -/
theorem failed_submit_preserves_time_causes :
    let rt : Route := { id := 1, source := src }
    let failAt (w : Option Nat) : Input :=
      { event := .finish 0 (.failure .invalidArgument), wall := w }
    let openExp := run rt [take, beginSend, failAt (some 4)]
    let closedExp := run rt [take, beginSend, close, failAt (some 4)]
    let closedClk := run rt [take, beginSend, close, failAt none]
    causeAndCode openExp = some (.expired, some .deadlineExceeded) ∧
    counter openExp .expired = 1 ∧ counter openExp (.failed .unknown) = 0 ∧
    causeAndCode closedExp = some (.expired, some .deadlineExceeded) ∧
    causeAndCode closedClk = some (.clock, some .internal) := by decide

/--  (`goodLate`):
a timely-started submit that returns `.success` at elapsed 4 (past TTL 2) commits as forwarded
with zero loss and zero RPC errors. -/
theorem late_success_commits_cleanly :
    let rt : Route := { id := 1, source := src }
    let s := run rt [take, beginSend, { event := .finish 0 .success, wall := some 4 }]
    s.physical = [0] ∧ s.attemptsLog = [] ∧ rpc (s.journal 0) = none ∧ s.busy = none ∧
    s.journal 0 = some (.forwarded (transfer rt f)) := by decide

/--  (`oldVictim`, `openDrain`):
1. Displacing a positive-TTL victim while the clock is unreadable classifies the victim as
   `.clock`, NOT `.full`.
2. Rescanning/draining a parked expired ticket on an OPEN route drops it as `.expired` (`parked =
   []`, `DeadlineExceeded`). -/
theorem victim_clock_and_open_drain_rescan :
    let topic : Uri := ⟨"b", 7, 1, 1, 32768⟩
    let pub : Frame := { f with kind := .publish, source := topic, sink := none }
    let full (x : Frame) (w : Option Nat) : Input :=
      { event := .receiveFrame (.message x) .full .worker, wall := w }
    let victims := run { r with source := topic, slots := 1, overflow := .oldest }
      [full pub (some 0), full { pub with ttl := 0, id := ⟨94208, 9223372036854775808⟩ } none]
    let drained := run r [full f (some 0), { event := .drain 0, wall := some 4 }]
    victims.parked = [1] ∧
    causeAndCode victims = some (.clock, none) ∧
    drained.parked = [] ∧
    causeAndCode drained = some (.expired, some .deadlineExceeded) := by decide

/-- Standalone dispatcher authorization is distinct from the Streamer's encoding filter.
Both map to PermissionDenied. Neither creates a new policy gate on the admitted control. -/
theorem route_permission_denied_and_internal_fallback :
    let denied := { r with encoding := some (9, []) }
    let msg := { f with payload := .serialized 1 [7] }
    let read : Input := { event := .receiveFrame (.message msg) .available .worker }
    let rejected := run denied [read]
    let ok := run r [read, beginSend, { event := .finish 0 .success }]
    causeAndCode rejected = some (.encoding 9, some .permissionDenied) ∧
    counter rejected (.encoding 9) = 1 ∧ rejected.tx 0 = [] ∧
    ok.journal 0 = some (.forwarded (transfer r msg)) ∧
    counter ok .routeUnauthorized = 0 ∧
    code .routeUnauthorized = .permissionDenied ∧
    code (.failed .outOfRange) = .internal ∧
    code (.failed .unknown) = .unknown := by decide

/-- (`dsn~up-attributes-traceparent~3`):
Controls, spaces, newlines, NUL, and version-`00` extensions are rejected
identically by `traceValid` and `limits`, while empty strings, valid `00`, and valid later-version
visible-ASCII prefixes pass. -/
theorem traceValid_controls_and_versions :
    let good00 := "00-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01"
    let good01 := "01-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01-ext"
    let bad00Ext := "00-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01-ext"
    let bad01Nl := "01-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01-a\nb"
    let bad01Nul := "01-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01-a\x00b"
    let bad01Sp := "01-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01-a b"
    traceValid "" = true ∧ traceValid good00 = true ∧ traceValid good01 = true ∧
    traceValid bad00Ext = false ∧ traceValid bad01Nl = false ∧
    traceValid bad01Nul = false ∧ traceValid bad01Sp = false ∧
    limits r { f with trace := some bad01Nl } = some .envelope ∧
    limits r { f with trace := some good01 } = none := by decide

/-- For ineligible metadata (`req~up-streamer-carrier-metadata-convert-or-refuse~1`),
`req~up-streamer-carrier-metadata-conversion-meaning-preserved~1` and
`req~up-streamer-carrier-metadata-conversion-context-preserved~1` constrain conversion.
A refusal names its cause (`req~up-streamer-carrier-metadata-refusal-names-cause~1`).
The C3 success control follows
`req~up-streamer-carrier-metadata-conversion-no-protection-claim-on-input-change~1`.
With `raw = [1]`, `meaning = [1]`, `parses = false`, and
`conversion = some []`, semantic verification rejects `[]` while accepting a meaning-and-context-
preserving conversion and dropping the stale protection claim on covered-input change. -/
theorem metadata_c3_regression :
    let sem : MetadataSemantics :=
      { decodeEgress := fun _ bs => if bs.isEmpty then none else some (bs, 0)
        coveredInputChanged := fun _ raw _ out => raw != out }
    let rt : Route := { r with semantics := sem }
    let badC3 : Frame :=
      { f with meaning := [1], claimed := true,
               metadata := { raw := [1], parses := false, conversion := some [] } }
    let goodConv : Frame :=
      { f with meaning := [1], claimed := true,
               metadata := { raw := [2], parses := false, changed := true,
                             conversion := some [1] } }
    limits rt badC3 = some .metadata ∧
    faithfulUnder sem rt badC3 (transfer rt badC3) = false ∧
    limits rt goodConv = none ∧
    faithfulUnder sem rt goodConv (transfer rt goodConv) = true ∧
    (transfer rt goodConv).claimed = false := by decide

/-- Full forwarding-path regression:
1. `badC3` (claimed `[1]` converted to undecodable `[]`) yields one `.metadata` refusal, zero
   invocations, zero physical sends, and no forwarded entry across `receive`/`start`/`finish`.
2. Valid conversion (`goodConv`) and changed-input conversion even with `changed := false`
   (`suppressClaim`) both forward faithfully with `claimed = false` (claim suppressed on covered
   change).
3. Valid reuse (`goodReuse`) forwards with `converted = false`, `claimed = true`, and
   `faithfulUnder = true`.
4. Late successful return (at `wall = some 4`, past TTL `2`) of a timely-started valid conversion
   still commits as `.forwarded` with `faithfulUnder = true` and zero loss.
5. Refusal precedence: expiry, unreadable clock, and closed gate beat semantic `.metadata`, while
   semantic `.metadata` beats payload encoding refusal. -/
theorem streamer_metadata_forwarding_regression :
    let sem : MetadataSemantics :=
      { decodeEgress := fun _ bs => if bs.isEmpty then none else some (bs, 0)
        coveredInputChanged := fun _ raw _ out => raw != out }
    let rt : Route := { r with semantics := sem, encoding := some (9, [65535]) }
    let badC3 : Frame :=
      { f with meaning := [1], claimed := true, payload := .serialized 1 [9],
               metadata := { raw := [1], parses := false, conversion := some [] } }
    let goodConv : Frame :=
      { f with meaning := [1], claimed := true,
               metadata := { raw := [2], parses := false, changed := true,
                             conversion := some [1] } }
    let suppressClaim : Frame :=
      { f with meaning := [1], claimed := true,
               metadata := { raw := [2], parses := false, changed := false,
                             conversion := some [1] } }
    let goodReuse : Frame :=
      { f with meaning := [1], claimed := true,
               metadata := { raw := [1], parses := true, sameMeaning := true,
                             fits := true, update := false } }
    let recv (x : Frame) : Input := { event := .receiveFrame (.message x) .available .worker }
    let sBad := run rt [recv badC3, beginSend, { event := .finish 0 .success }]
    let sConv := run rt [recv goodConv, beginSend, { event := .finish 0 .success }]
    let sSupp := run rt [recv suppressClaim, beginSend, { event := .finish 0 .success }]
    let sReuse := run rt [recv goodReuse, beginSend, { event := .finish 0 .success }]
    let sLate := run rt [recv goodConv, beginSend,
      { event := .finish 0 .success, wall := some 4 }]
    counter sBad .metadata = 1 ∧ sBad.pending 0 = none ∧ sBad.physical = [] ∧
    causeAndCode sBad = some (.metadata, some .invalidArgument) ∧
    sConv.physical = [0] ∧ sConv.journal 0 = some (.forwarded (transfer rt goodConv)) ∧
    (transfer rt goodConv).claimed = false ∧
    faithfulUnder sem rt goodConv (transfer rt goodConv) = true ∧
    sSupp.physical = [0] ∧ sSupp.journal 0 = some (.forwarded (transfer rt suppressClaim)) ∧
    (transfer rt suppressClaim).claimed = false ∧
    faithfulUnder sem rt suppressClaim (transfer rt suppressClaim) = true ∧
    sReuse.physical = [0] ∧ sReuse.journal 0 = some (.forwarded (transfer rt goodReuse)) ∧
    (transfer rt goodReuse).converted = false ∧ (transfer rt goodReuse).claimed = true ∧
    faithfulUnder sem rt goodReuse (transfer rt goodReuse) = true ∧
    sLate.physical = [0] ∧ sLate.attemptsLog = [] ∧ rpc (sLate.journal 0) = none ∧
    counter sLate .expired = 0 ∧
    sLate.journal 0 = some (.forwarded (transfer rt goodConv)) ∧
    refusal rt false (some 4) badC3 = some .expired ∧
    refusal rt false none badC3 = some .clock ∧
    refusal rt true (some 0) badC3 = some .gated ∧
    refusal rt false (some 0) badC3 = some .metadata := by decide

/-- (`req~up-streamer-refusal-cause-precedence~2`, Stage 5 `~2` verification):
1. A post-submit format failure (`.invalidArgument`) disposed while the route gate is disabled
   records `.gatedFailed .invalidArgument` (preserving the underlying next-hop failure detail),
   increments the egress send-failure counter once with ZERO extra gated count, and answers
   RPC status `Unavailable`.
2. Expiry and unreadable clock still preempt the disabled gate on failed submit. -/
theorem closed_failure_preserves_detail_and_precedence :
    let s := run r [take, beginSend, close, { event := .finish 0 (.failure .invalidArgument) }]
    let sExp := run r [take, beginSend, close,
      { event := .finish 0 (.failure .invalidArgument), wall := some 4 }]
    let sClk := run r [take, beginSend, close,
      { event := .finish 0 (.failure .invalidArgument), wall := none }]
    causeAndCode s = some (.gatedFailed .invalidArgument, some .unavailable) ∧
    counter s (.failed .unknown) = 1 ∧ counter s .gated = 0 ∧
    causeAndCode sExp = some (.expired, some .deadlineExceeded) ∧
    causeAndCode sClk = some (.clock, some .internal) := by decide

-- Refusal precedence and unreserved generation, including a failed ID source.
#guard (match (run r [take, beginSend, close,
    { event := .finish 0 (.failure .invalidArgument) }]).journal 0 with
  | some (.discarded l) => l.cause == .gatedFailed .invalidArgument
  | _ => false) = true

#guard (ingest { routes := [(r, {})] }
    { f with source := ⟨"other", 10, 1, 1, 0⟩ } .available (some 0) .worker {}).unreservedLog =
  [⟨0, true, some (.generated ⟨.unreserved 0, f.id, ⟨"b", 5, 1, 1, 1⟩, ⟨"other", 10, 1, 1, 0⟩,
    f.priority, f.ttl, .internal⟩), 0, 1⟩]

#guard (ingest { routes := [(r, {})] }
    { f with source := ⟨"other", 10, 1, 1, 0⟩ } .available (some 0) .worker
    { idSourceAvailable := false }).unreservedLog =
  [⟨0, true, some (.failed false true), 0, 1⟩]

#guard (ingest { routes := [(r, {})] }
    { f with kind := .publish, source := ⟨"other", 10, 1, 1, 32768⟩, sink := none }
    .available (some 0) .worker {}).unreservedLog =
  [⟨0, false, none, 0, 0⟩]

private def oneSlot : Route := { r with slots := 1, retries := 2 }

private def dataFrame : Frame := { f with payload := .serialized 7 [9] }

private def contender : Frame := { f with id := ⟨28673, 9223372036854775808⟩ }

private def readFrame (x : Frame) (c : Capacity := .available) : Input :=
  { event := .receiveFrame (.message x) c .worker }

private def finish (i : Nat) (result : Return) : Input := { event := .finish i result }

private def lossAt (s : State) (i : Nat) : Option (Cause × Option UCode) :=
  match s.journal i with
  | some (.discarded d) => some (d.cause, (d.rpc.bind Report.generated).map ErrorReply.status)
  | _ => none

private def failureAt (s : State) (i : Nat) : Option FailureDetail :=
  match s.journal i with
  | some (.discarded d) => d.failure
  | _ => none

private def requestA : Frame :=
  { dataFrame with id := ⟨28677, 9223372036854775818⟩, ttl := 20 }

private def requestB : Frame := { requestA with id := ⟨28678, 9223372036854775818⟩ }

private def admitA : Input := { readFrame requestA with wall := some 2 }

private def startAt3 (i : Nat) : Input := { event := .start i, wall := some 3 }

private def parkB (atMs : Nat) : Input := { readFrame requestB .full with wall := some atMs }

private def timeoutAt (i : Nat) (wall : Option Nat) : Input :=
  { event := .finish i (.failure .deadlineExceeded), wall }

/-- A byte send times out at 5 with 15 ms left on the request. The open route has fuel
and space. The operation result survives, but the submitted reply reports Internal. -/
theorem transport_timeout_live :
    let rt := { oneSlot with egress := .bytes }
    let sent := run rt [admitA, startAt3 0]
    let sample (w : Option Nat) := applyInput rt sent (timeoutAt 0 w)
    let live := sample (some 5)
    envelope requestA ∧ requestA.id.created = 0 ∧ requestA.ttl = 20 ∧
    hasRoom rt sent 0 ∧ (sent.pending 0).map Ticket.fuel = some 2 ∧
    expiry requestA (some 5) = none ∧ sent.gate = none ∧ live.tx 0 = [⟨none, 0⟩] ∧
    lossAt live 0 = some (.failed .deadlineExceeded, some .internal) ∧
    failureAt live 0 = some ⟨.deadlineExceeded, true, true, false, false, false⟩ ∧
    live.attemptsLog = [0] ∧ rpc (live.journal 0) = some .sent ∧
    counter live (.failed .unknown) = 1 ∧ counter live .expired = 0 ∧ counter live .full = 0 ∧
    lossAt (sample (some 20)) 0 = lossAt live 0 ∧
    lossAt (sample (some 22)) 0 = some (.expired, some .deadlineExceeded) ∧
    counter (sample (some 22)) .expired = 1 ∧ counter (sample (some 22)) (.failed .unknown) = 0
    := by decide

/-- An unrelated owner fills the only slot. A terminal timeout still maps to Internal.
Check the genuine expiry, unreadable clock and gate overrides on the same submission. -/
theorem transport_timeout_occupied :
    let rt := { oneSlot with egress := .bytes }
    let sent := run rt [{ readFrame requestA .full with wall := some 2 },
      { readFrame requestB with wall := some 2 }, startAt3 1]
    let sample (s : State) (w : Option Nat) := applyInput rt s (timeoutAt 1 w)
    let live := sample sent (some 5)
    let gated := applyInput rt sent close
    let blocked := sample gated (some 5)
    let late := sample sent (some 22)
    let blind := sample gated none
    hasRoom rt sent 1 = false ∧ expiry requestB (some 5) = none ∧
    live.owners = [0] ∧ live.attemptsLog = [1] ∧ rpc (live.journal 1) = some .sent ∧
    lossAt live 1 = some (.failed .deadlineExceeded, some .internal) ∧
    failureAt live 1 = some ⟨.deadlineExceeded, true, true, false, true, false⟩ ∧
    counter live (.failed .unknown) = 1 ∧ counter live .expired = 0 ∧ counter live .full = 0 ∧
    lossAt late 1 = some (.expired, some .deadlineExceeded) ∧
    counter late .expired = 1 ∧ counter late (.failed .unknown) = 0 ∧
    lossAt (sample gated (some 22)) 1 = lossAt late 1 ∧
    lossAt blind 1 = some (.clock, some .internal) ∧ counter blind .clock = 1 ∧
    counter blind (.failed .unknown) = 0 ∧
    lossAt blocked 1 = some (.gatedFailed .deadlineExceeded, some .unavailable) ∧
    failureAt blocked 1 = some ⟨.deadlineExceeded, true, true, false, true, true⟩ ∧
    counter blocked (.failed .unknown) = 1 ∧ counter blocked .gated = 0 := by decide

/-- With zero retries and one slot, B parks at 4 or 6 around A's failure at 5. Both traces
end with B parked and A charged once. Only the earlier arrival also prevented retention. -/
theorem simultaneous_retry_stops :
    let rt := { oneSlot with retries := 0 }
    let sent := run rt [admitA, startAt3 0]
    let occupied := applyInput rt sent (parkB 4)
    let failedA := { fail with wall := some 5 }
    let early := applyInput rt occupied failedA
    let late := applyInput rt (applyInput rt sent failedA) (parkB 6)
    hasRoom rt sent 0 ∧ hasRoom rt occupied 0 = false ∧
    (sent.pending 0).map Ticket.fuel = some 0 ∧ (occupied.pending 0).map Ticket.fuel = some 0 ∧
    early.parked = [1] ∧ late.parked = [1] ∧
    lossAt early 0 = some (.failed .unavailable, some .unavailable) ∧
    lossAt late 0 = lossAt early 0 ∧ early.attemptsLog = [0] ∧ late.attemptsLog = [0] ∧
    counter early (.failed .unknown) = 1 ∧ counter late (.failed .unknown) = 1 ∧
    counter early .full = 0 ∧ counter late .full = 0 ∧
    failureAt early 0 = some ⟨.unavailable, false, false, true, true, false⟩ ∧
    failureAt late 0 = some ⟨.unavailable, false, false, true, false, false⟩ ∧
    early.journal 0 ≠ late.journal 0 ∧ early ≠ late := by
  dsimp only
  repeat' first | apply And.intro | decide
  intro h
  exact (by decide : _ ≠ _) (congrArg (fun s : State => s.journal 0) h)

/-- P53/P54. An arrival cannot take a retry's reservation. After disposition another
occurrence can take it. The control without the contender leaves the same budget. -/
theorem occupied_retry_interleaving :
    let retry := [take, beginSend, fail, beginSend]
    let blocked := retry ++ [readFrame contender .full]
    let a := run oneSlot retry
    let b := run oneSlot blocked
    let c := run oneSlot (blocked ++ [fail])
    let d := run oneSlot (retry ++ [fail])
    let e := run oneSlot (blocked ++ [fail, beginSend, finish 0 .success])
    let after := applyInput oneSlot e (readFrame contender .full)
    a.parked = [] ∧ a.owners = [0] ∧ a.activeSlot 0 = some (4, 0, 1) ∧
    b.owners = [0] ∧ b.parked = [] ∧ b.pending 1 = none ∧
    lossAt b 1 = some (.full, some .resourceExhausted) ∧
    counter b .full = 1 ∧ counter b (.failed .unknown) = 0 ∧
    c.owners = [0] ∧ c.parked = [0] ∧ c.journal 0 = none ∧
    (c.pending 0).map Ticket.fuel = some 1 ∧ c.pending 0 = d.pending 0 ∧
    e.owners = [] ∧ e.journal 0 = some (.forwarded (transfer oneSlot f)) ∧
    after.owners = [2] ∧ after.parked = [2] := by decide

private def stopped (a : Return) (rt : Route := oneSlot) : State :=
  run rt [readFrame f .full, readFrame contender, { event := .start 1 }, finish 1 a]

/-- RE3 for ordinary failure and lost acknowledgment. Without explicit `.unknown` opt-in,
`.ackLost` terminates as `.failed .unknown` (`Unknown`); with explicit `.unknown` opt-in, only
capacity prevents retry (`.retentionFull .unknown` / `ResourceExhausted`). Contrast format,
eligibility, retry count, and the case of an already reserved first send. -/
theorem retention_stop_codes :
    let optInSlot : Route := { oneSlot with transient := [.unavailable, .unknown],
                                            eligible := [.unavailable, .unknown] }
    let lost := stopped .ackLost
    let lostOptIn := stopped .ackLost optInSlot
    let full := stopped (.failure .unavailable)
    let exhausted := stopped (.failure .unavailable) { oneSlot with retries := 0 }
    let no := stopped (.failure .unavailable) { oneSlot with eligible := [] }
    let owner := run oneSlot [readFrame f .full, beginSend, fail]
    lossAt full 1 = some (.retentionFull .unavailable, some .resourceExhausted) ∧
    full.parked = [0] ∧ full.owners = [0] ∧ full.physical = [] ∧
    counter full (.failed .unknown) = 1 ∧ counter full .full = 0 ∧
    lossAt lost 1 = some (.failed .unknown, some .unknown) ∧ lost.physical = [1] ∧
    failureAt full 1 = some ⟨.unavailable, false, false, false, true, false⟩ ∧
    failureAt lost 1 = some ⟨.unknown, true, true, false, true, false⟩ ∧
    lossAt lostOptIn 1 = some (.retentionFull .unknown, some .resourceExhausted) ∧
    failureAt lostOptIn 1 = some ⟨.unknown, false, false, false, true, false⟩ ∧
    lostOptIn.physical = [1] ∧
    failureAt exhausted 1 = some ⟨.unavailable, false, false, true, true, false⟩ ∧
    failureAt no 1 = some ⟨.unavailable, false, true, false, true, false⟩ ∧
    counter lost (.failed .unknown) = 1 ∧ counter lost .full = 0 ∧
    lossAt (stopped (.failure .invalidArgument)) 1 =
      some (.failed .invalidArgument, some .invalidArgument) ∧
    lossAt exhausted 1 = some (.failed .unavailable, some .unavailable) ∧
    lossAt no 1 = lossAt exhausted 1 ∧ owner.owners = [0] ∧ owner.parked = [0] ∧
    counter owner (.failed .unknown) = 0 := by decide

/-- Competing clock, expiry and gate decisions are sampled on the actual failed return.
Closed-gate disposal preserves `.unknown` as the underlying status detail for `.ackLost`. -/
theorem retention_competing_causes :
    let xs := [readFrame f .full, readFrame contender, { event := .start 1 }, close]
    let sample (w : Option Nat) := run oneSlot (xs ++ [{ finish 1 .ackLost with wall := w }])
    lossAt (sample none) 1 = some (.clock, some .internal) ∧
    lossAt (sample (some 4)) 1 = some (.expired, some .deadlineExceeded) ∧
    lossAt (sample (some 0)) 1 = some (.gatedFailed .unknown, some .unavailable) ∧
    failureAt (sample (some 0)) 1 = some ⟨.unknown, true, true, false, true, true⟩ ∧
    counter (sample (some 0)) (.failed .unknown) = 1 ∧ counter (sample (some 0)) .full = 0 ∧
    counter (sample (some 0)) .gated = 0 := by decide

/-- A parked descriptor plans one copy. Actual copies occur only at successful submit checks.
On a default route `.ackLost` consumes its slot and discards without a third refill; on an
explicit `.unknown` opt-in route, a consuming failure and a lost acknowledgment each require
a different refill. -/
theorem fresh_slot_refills :
    let optInSlot : Route := { oneSlot with transient := [.unavailable, .unknown],
                                            eligible := [.unavailable, .unknown] }
    let xs := [readFrame dataFrame .full]
    let all := xs ++ [beginSend, fail, beginSend, finish 0 .ackLost, beginSend, finish 0 .success]
    let defaultFinal := run oneSlot all
    let a := run optInSlot xs
    let b := applyInput optInSlot a beginSend
    let c := applyInput optInSlot b fail
    let d := applyInput optInSlot c beginSend
    let e := applyInput optInSlot d (finish 0 .ackLost)
    let final := run optInSlot all
    let bytes := run { optInSlot with egress := .bytes } all
    defaultFinal.copies 0 = 2 ∧ defaultFinal.activeSlot 0 = none ∧
    defaultFinal.physical = [0] ∧ lossAt defaultFinal 0 = some (.failed .unknown, some .unknown) ∧
    a.copies 0 = 0 ∧ (a.pending 0).map (·.carrier.copies) = some 1 ∧
    a.activeSlot 0 = none ∧ b.activeSlot 0 = some (4, 0, 0) ∧ b.copies 0 = 1 ∧
    c.activeSlot 0 = none ∧ c.copies 0 = 1 ∧ d.activeSlot 0 = some (4, 0, 1) ∧
    d.copies 0 = 2 ∧ e.activeSlot 0 = none ∧ e.copies 0 = 2 ∧
    final.tx 0 = [⟨some (4, 0, 0), 1⟩, ⟨some (4, 0, 1), 1⟩, ⟨some (4, 0, 2), 1⟩] ∧
    final.copies 0 = 3 ∧ final.activeSlot 0 = none ∧ final.physical = [0, 0] ∧
    bytes.tx 0 = [⟨none, 0⟩, ⟨none, 0⟩, ⟨none, 0⟩] ∧ bytes.copies 0 = 0 := by decide

/-- Zero retries still permits the deferred first attempt. No sampled time failure or
earlier gate closure can start it. A successful late return consumes only that one call. -/
theorem deferred_first_attempt :
    let rt := { oneSlot with retries := 0 }
    let read := readFrame dataFrame .full
    let waiting := run rt [read]
    let refused := run rt [read, { beginSend with wall := none }]
    let gated := run rt [read, close, beginSend]
    let failedOnce := run rt [read, beginSend, fail]
    let late := run rt [read, beginSend, close, { finish 0 .success with wall := some 4 }]
    (waiting.pending 0).map Ticket.fuel = some 1 ∧ waiting.tx 0 = [] ∧
    refused.tx 0 = [] ∧ causeAndCode refused = some (.clock, some .internal) ∧
    gated.tx 0 = [] ∧ causeAndCode gated = some (.gated, some .unavailable) ∧
    failedOnce.pending 0 = none ∧ failedOnce.owners = [] ∧ failedOnce.copies 0 = 1 ∧
    causeAndCode failedOnce = some (.failed .unavailable, some .unavailable) ∧
    late.journal 0 = some (.forwarded (transfer rt dataFrame)) ∧
    late.copies 0 = 1 ∧ late.physical = [0] ∧ late.attemptsLog = [] ∧
    counter late .gated = 0 ∧
    counter late .expired = 0 ∧ rpc (late.journal 0) = none := by decide

#guard (stopped .ackLost).attemptsLog == [1]

#guard (run { oneSlot with overflow := .oldest }
  [take, beginSend, fail, beginSend, readFrame contender .full]).owners == [0]

#guard (run { oneSlot with slots := 0 } [take, beginSend, fail]).owners == []

#guard (run oneSlot [readFrame dataFrame, beginSend, beginSend, fail, fail]).copies 0 == 1

private def monitored : Route := { r with monitors := [7, 7] }

private def trip (m : Nat) : Input := { event := .close (.tripped m 7) }

private def seededGate : State :=
  { gate := some (.tripped 0 7)
    causes := fun _ => ⟨true, 0xfffffffe, false⟩ }

private def gateRound (s : State) : State :=
  [close, trip 0, trip 1].foldl (applyInput monitored) s

private def expectedReport (c : Tally) : GateReport :=
  ⟨some (.tripped 0 7), [(.disabled, c), (.tripped 0 7, c), (.tripped 1 7, c)]⟩

/-- RG16 checks each record at M, M+1 and M+2, including two monitors with one condition.
The mode and route projections retain the original trip through later operator disables. -/
theorem gate_record_limits :
    let a := gateRound seededGate
    let b := gateRound a
    let c := gateRound b
    let exactM := expectedReport ⟨true, 0xffffffff, false⟩
    let lower := expectedReport ⟨true, 0xffffffff, true⟩
    routeReport monitored a = exactM ∧ modeReport monitored a = (4, exactM) ∧
    routeReport monitored b = lower ∧ modeReport monitored b = (4, lower) ∧
    routeReport monitored c = lower ∧ modeReport monitored c = (4, lower) ∧
    counter c .gated = 0 := by decide

/-- Undeclared indices and wrong conditions cannot close a gate. Later legitimate trips are
counted per monitor without relabeling an earlier operator action. -/
theorem monitor_separation :
    let bad := run monitored [trip 2, { event := .close (.tripped 1 9) }]
    let s := run monitored [close, trip 0, trip 0, trip 1]
    bad.gate = none ∧ (bad.causes (.tripped 1 9)).present = false ∧
    routeReport monitored s =
      ⟨some .disabled, [(.disabled, ⟨true, 1, false⟩),
        (.tripped 0 7, ⟨true, 2, false⟩), (.tripped 1 7, ⟨true, 1, false⟩)]⟩ ∧
    counter s .gated = 0 := by decide

private def foreignMsg : Frame := { f with source := { src with host := "c" } }

private def foreignStep (s : Streamer) : Streamer :=
  ingest s foreignMsg .available (some 0) .worker {}

private def firstReply (s : Streamer) : Option ErrorReply :=
  match s.unreservedLog.head?.bind UnreservedEvent.generation with
  | some (.generated a) => some a
  | _ => none

/-- Global reporting saturates at the same 32-bit bound. The allocation ordinal still
advances, so no generated reply key repeats even after an unsent event at saturation. -/
theorem global_report_limits :
    let m := 0xffffffff
    let seed : Streamer := ⟨[(r, {})], m - 1, m - 1, []⟩
    let a := foreignStep seed
    let b := foreignStep a
    let c := foreignStep b
    a.unreservedReport = ⟨true, 0xffffffff, false⟩ ∧
    b.unreservedReport = ⟨true, 0xffffffff, true⟩ ∧
    c.unreservedReport = b.unreservedReport ∧ c.unsentRpc = 0xffffffff ∧
    c.unreservedOrdinal = m + 2 ∧ c.unreservedLog =
      [unreservedEvent (m - 1) foreignMsg {}, unreservedEvent m foreignMsg {},
       unreservedEvent (m + 1) foreignMsg {}] ∧
    c.unreservedLog.map (fun e => match e.generation with
      | some (.generated a) => some a.fresh
      | _ => none) =
      [some (.unreserved (m - 1)), some (.unreserved m), some (.unreserved (m + 1))] ∧
    c.routes.head?.map (fun p => counter p.2 .unreserved) = some 0 := by decide

/-- P28/P57. Same issuer, different requests, both ordinals zero. The failed reverse path
still consumes a distinct key and selects Internal for an isolated unreserved source. -/
theorem route_zero_distinct :
    let rt := { r with id := 0 }
    let u := foreignStep { routes := [(rt, {})] }
    let v := ingest u contender .available (some 4) .worker {}
    let a := firstReply v
    let b := v.routes.head?.bind (fun x => match x.2.journal 0 with
      | some (.discarded d) => d.rpc.bind Report.generated
      | _ => none)
    envelope foreignMsg ∧ envelope contender ∧
    a.map ErrorReply.reqid ≠ b.map ErrorReply.reqid ∧
    a.map ErrorReply.fresh = some (.unreserved 0) ∧
    b.map ErrorReply.fresh = some (.reserved 0 0) ∧
    a.map ErrorReply.status = some .internal ∧ b.map ErrorReply.status = some .deadlineExceeded ∧
    v.unreserved = 1 ∧ v.unsentRpc = 1 ∧ v.unreservedLog.map (·.transportCalls) = [0] ∧
    code (.failed .unavailable) = .unavailable ∧ code (.failed .invalidArgument) = .invalidArgument
    := by decide

#guard (activate [r, { r with source := foreignMsg.source }]).isNone

#guard (activate [r, { r with id := 0, source := foreignMsg.source }]).isSome

#guard (ingest { routes := [(r, {}), (r, {})] }
  f .available (some 4) .worker {}).routes.map (·.2.next) == [0, 0]

/-- MD1. A covered layout change breaks reuse even though all four byte flags pass.
Declined reuse requires conversion (`req~up-streamer-carrier-metadata-fallback-convert~1`).
With no converter, eligible bytes may be reused without the stale claim
(`req~up-streamer-carrier-metadata-egress-row~1`, MD1,
up-l2/streamer/egress-metadata-and-invariants.adoc:376). -/
theorem declined_reuse_converts :
    let sem : MetadataSemantics :=
      ⟨fun _ bs => some (bs, 0), fun a _ b _ => a != b⟩
    let rt := { r with outputLayout := 1, semantics := sem }
    let input :=
      { dataFrame with
        meaning := [1], claimed := true,
        metadata := { raw := [1], conversion := some [1] } }
    let changed := { input with metadata := { input.metadata with update := true } }
    let raw := { input with metadata := { input.metadata with conversion := none } }
    let miss := { input with meaning := [3] }
    let plan := transfer rt input
    let s := run rt [readFrame input, beginSend, fail, beginSend, finish 0 .success]
    input.metadata.reusable ∧ reuseSound sem rt input = false ∧
    conversionSound sem rt input [1] ∧ limits rt input = none ∧
    plan.converted ∧ plan.rebuilt ∧ plan.claimed = false ∧ plan.metadata = [1] ∧
    faithful rt input plan ∧ witnessed plan ∧
    faithful rt input { plan with converted := false } = false ∧
    faithful rt input { plan with claimed := true } = false ∧
    limits rt changed = none ∧ (transfer rt changed).claimed = false ∧
    limits rt raw = none ∧ (transfer rt raw).converted = false ∧
    (transfer rt raw).rebuilt ∧ (transfer rt raw).claimed = false ∧
    limits rt miss = some .metadata ∧
    s.journal 0 = some (.forwarded plan) ∧ s.copies 0 = 2 ∧ counter s .metadata = 0 := by decide

#guard (run monitored [trip 1]).gate == some (.tripped 1 7)

#guard ((foreignStep { routes := [] }).unreservedReport).count == 1

#guard lossAt (stopped (.failure .unavailable) { oneSlot with transient := [] }) 1 ==
  some (.failed .unavailable, some .unavailable)

#guard code (.failed .deadlineExceeded) == .internal && code .expired == .deadlineExceeded

#guard code .unreserved == .internal && code (.encoding 0) == .permissionDenied

#guard let sem : MetadataSemantics := ⟨fun _ b => some (b, 0), fun _ _ _ _ => false⟩
  let rt := { r with semantics := sem }
  let msg := { f with metadata := { raw := [2], conversion := some [1] }, meaning := [1] }
  limits rt msg == none && (transfer rt msg).converted && (transfer rt msg).metadata == [1]

namespace HammerFixA1

private def src : Uri := ⟨"ecua", 1, 1, 1, 0x8000⟩

private def ident : Id := ⟨0x0190000000007001, 0x8000000000000001⟩

private def route1 : Route :=
  { id := 1, source := src, ingress := .slot, egress := .slot, names := [7], envelopeSlots := 5 }

private def route2 : Route := { route1 with id := 2 }

private def serFrame : Frame :=
  { id := ident, kind := .publish, source := src, payload := .serialized 0 [0x01] }

private def natFrame : Frame :=
  { id := ident, kind := .publish, source := src, payload := .native 7 4 4 0x1000 }

/-- The native frame needs as many
envelope fields as the serialized one and is refused the same way, and duplicate source
reservations are refused at checked activation. -/
theorem h2_09_envelope_and_activation_regression :
    headerWidth serFrame = 6 ∧ headerWidth natFrame = 6 ∧
    limits route1 serFrame = some .envelope ∧ limits route1 natFrame = some .envelope ∧
    limits { route1 with envelopeSlots := 6 } natFrame = none ∧
    (activateChecked [route1, route2]).isNone = true ∧
    (activateChecked [route1]).isSome = true := by
  decide

end HammerFixA1

namespace W0DCarrier

private def src : Uri := ⟨"ecua", 1, 1, 1, 0x8000⟩

private def ident : Id := ⟨0x0190000000007001, 0x8000000000000001⟩

private def natPayload : Payload := .native 7 4 4 0x1000

private def natId : NativeIdentity := ⟨7, 0x0011, 8⟩

private def route1 : Route :=
  { id := 1, source := src, ingress := .slot, egress := .slot, names := [7],
    declaredNative := [natId], ingressNative := some natId, egressNative := some natId,
    envelopeSlots := 6 }

private def natFrame : Frame :=
  { id := ident, kind := .publish, source := src, payload := natPayload }

private def ownedIn : Route := { route1 with ingress := .owned }

private def ownedOut : Route := { route1 with egress := .owned }

private def bytesIn : Route := { route1 with ingress := .bytes }

private def mismatchEnc : Route :=
  { ownedIn with egressNative := some { natId with encoding := 0x0012 } }

private def mismatchAlign : Route :=
  { ownedIn with egressNative := some { natId with alignment := 16 } }

private def zeroAlignId : NativeIdentity := { natId with alignment := 0 }

private def zeroAlignRoute : Route :=
  { ownedIn with declaredNative := [zeroAlignId],
                 ingressNative := some zeroAlignId, egressNative := some zeroAlignId }

private def unboundNativeRoute : Route := { ownedIn with egressNative := none }

private def forward (r : Route) : State :=
  run r [{ event := .receiveFrame (.message natFrame) .available .worker },
    { event := .start 0 }, { event := .finish 0 .success }]

/-- (`B3`, restated) Owned + Native regression with a real Owned witness: an Owned ingress (or
egress) leg evidences owned private storage and is admitted with the full identity on both legs,
by `checkNative` and by the forwarding admission itself, while a byte-only leg stays refused; a
transcoding attempt (another encoding on egress) and an undeclared identity are refused. -/
theorem owned_native_regression :
    ownedIn.legs = some ⟨.ownedPrivate, .zeroCopySlot⟩ ∧
    ownedOut.legs = some ⟨.zeroCopySlot, .ownedPrivate⟩ ∧ bytesIn.legs = none ∧
    checkPayload ownedIn natPayload = none ∧ checkPayload route1 natPayload = none ∧
    checkPayload bytesIn natPayload = some .native ∧
    checkNative ownedIn [natId] natId natId natPayload = none ∧
    checkNative ownedOut [natId] natId natId natPayload = none ∧
    checkNative bytesIn [natId] natId natId natPayload = some .native ∧
    checkNative route1 [natId] natId { natId with encoding := 0x0012 } natPayload =
      some .native ∧
    checkNative route1 [] natId natId natPayload = some .native := by
  decide

/-- (`B3`, full receive and transfer path) Through the Streamer's own receive, submit and
successful return: an Owned-to-slot route forwards the native frame with one Streamer copy into
the egress loan; a slot-to-Owned route forwards it with no Streamer copy (the Owned egress
binding copies once); a byte-only ingress, a mismatched egress encoding or alignment, a
zero-aligned identity, an undeclared identity, and an unbound native leg are all refused live
at receive as `.native` and never forwarded. -/
theorem owned_native_forwarding_path :
    refusalNative ownedIn [natId] natId natId false (some 0) natFrame = none ∧
    refusalNative ownedOut [natId] natId natId false (some 0) natFrame = none ∧
    refusalNative bytesIn [natId] natId natId false (some 0) natFrame = some .native ∧
    ((forward ownedIn).journal 0).any (fun x => match x with
      | .forwarded c => c.copies == 1 | _ => false) = true ∧
    (forward ownedIn).copies 0 = 1 ∧
    ((forward ownedOut).journal 0).any (fun x => match x with
      | .forwarded c => c.copies == 0 | _ => false) = true ∧
    (forward ownedOut).copies 0 = 0 ∧
    ((forward bytesIn).journal 0).any (fun x => match x with
      | .discarded l => l.cause == .native | _ => false) = true ∧
    ((forward mismatchEnc).journal 0).any (fun x => match x with
      | .discarded l => l.cause == .native | _ => false) = true ∧
    ((forward mismatchAlign).journal 0).any (fun x => match x with
      | .discarded l => l.cause == .native | _ => false) = true ∧
    ((forward zeroAlignRoute).journal 0).any (fun x => match x with
      | .discarded l => l.cause == .native | _ => false) = true ∧
    ((forward { ownedIn with declaredNative := [] }).journal 0).any (fun x => match x with
      | .discarded l => l.cause == .native | _ => false) = true ∧
    ((forward unboundNativeRoute).journal 0).any (fun x => match x with
      | .discarded l => l.cause == .native | _ => false) = true := by
  decide +kernel

end W0DCarrier

namespace W0DFanout

private def src : Uri := ⟨"ecua", 1, 1, 1, 0x8000⟩

private def ident : Id := ⟨0x0190000000007001, 0x8000000000000001⟩

private def child1 : Route := { id := 1, source := src, envelopeSlots := 6 }

private def child2 : Route := { child1 with id := 2 }

private def group : FanoutGroup := ⟨src, [child1, child2]⟩

private def pubFrame : Frame :=
  { id := ident, kind := .publish, source := src, payload := .serialized 0 [0x01] }

private def wildRoute : Route := { child1 with source := { src with resource := 0xFFFF } }

private def grouped : Option Grouped :=
  (activateGrouped [] [group]).bind fun p => p.2.head?

private def all : Nat → Capacity := fun _ => .available

/-- Fan-out regression: two routes on one source stay refused by `activateChecked` (source
`Nodup` kept), the same two children activate as one Publish group, a wildcard source is
refused, a Request is refused at the group, and a Publish frame takes one reservation of both
open children at their child-local ordinals. -/
theorem grouped_fanout_regression :
    (activateChecked [child1, child2]).isNone = true ∧
    (activateChecked [wildRoute]).isNone = true ∧
    (activateChecked [child1]).isSome = true ∧
    (activateGrouped [] [{ group with source := wildRoute.source }]).isNone = true ∧
    grouped.any (fun g =>
      let req := ingestGrouped g { pubFrame with kind := .request } all (some 0) .worker {}
      let pub := ingestGrouped g pubFrame all (some 0) .worker {}
      req.reservations.isEmpty && req.refused == 1 &&
      pub.reservations == [⟨0, [(1, 0), (2, 0)]⟩]) = true := by
  decide +kernel

private def two1 : Route := { child1 with capacity := 2 }

private def one2 : Route := { child2 with capacity := 1 }

private def mixed : Grouped :=
  { group := ⟨src, [two1, one2]⟩, states := [(two1, {}), (one2, {})] }

private def onlyFirst : Nat → Capacity := fun i => if i = 1 then .available else .leave

private def start (i : Nat) : Input := { event := .start i }

private def done (i : Nat) : Input := { event := .finish i .success }

/-- (`B4`) Fan-out terminal-evidence regression. Mixed capacity observations: the first Publish
is taken by child 1 only. Diverging child ordinals: the second Publish is open at child 1's
ordinal `1` and child 2's ordinal `0`. Early and repeated reports release nothing while the
child tickets are open, and both children stay full (capacities `2` and `1`), so a repeated
Publish is taken by neither. Actual forwarding (start and successful return on the child's own
state) releases exactly that child's take; each reservation is released only after its last
child forwarded, and a further Publish is then taken again by both children. -/
theorem fanout_terminal_evidence_regression :
    (let g1 := ingestGrouped mixed pubFrame onlyFirst (some 0) .worker {}
     let g2 := ingestGrouped g1 pubFrame all (some 0) .worker {}
     let early := childTerminal (childTerminal (childTerminal g2 1 1) 1 2) 1 1
     let again := ingestGrouped early pubFrame all (some 0) .worker {}
     let f1 := childStep (childStep early 1 (start 1)) 1 (done 1)
     let f2 := childStep (childStep f1 2 (start 0)) 2 (done 0)
     let f3 := childStep (childStep f2 1 (start 0)) 1 (done 0)
     let g3 := ingestGrouped f3 pubFrame all (some 0) .worker {}
     let opened := fun (g : Grouped) => g.states.map fun x => (x.2.next, x.2.occupied)
     g1.reservations == [⟨0, [(1, 0)]⟩] &&
      g2.reservations == [⟨0, [(1, 0)]⟩, ⟨1, [(1, 1), (2, 0)]⟩] &&
      opened g2 == [(2, [1, 0]), (1, [0])] &&
      early.reservations == g2.reservations && opened early == opened g2 &&
      again.reservations == g2.reservations && opened again == opened g2 &&
      f1.reservations == [⟨0, [(1, 0)]⟩, ⟨1, [(2, 0)]⟩] &&
      (childTerminal f1 1 2).reservations == f1.reservations &&
      f2.reservations == [⟨0, [(1, 0)]⟩] &&
      f3.reservations == [] &&
      g3.reservations == [⟨2, [(1, 2), (2, 1)]⟩]) = true := by
  decide +kernel

private def rawTake : Input := { event := .receiveFrame (.message pubFrame) .available .worker }

/-- Direct child ingress regression from the checked activation of `group`. A raw
`.receiveFrame` addressed to child 1 would, as a route event, take the frame at ordinal `0`; as a
child event of the group it is rejected: no child takes, the group ordinal and reservations stay
empty, and the same frame still enters through `ingestGrouped` as one reservation of both open
children. A release that selects every take cannot strip those open takes. -/
theorem direct_child_ingress_rejected :
    grouped.any (fun g =>
      let direct := childStep g 1 rawTake
      let raw := applyInput child1 {} rawTake
      let pub := ingestGrouped direct pubFrame all (some 0) .worker {}
      raw.next == 1 && (raw.journal 0).isNone &&
      direct.reservations.isEmpty && direct.next == 0 &&
      direct.states.map (fun x => (x.2.next, x.2.occupied)) == [(0, []), (0, [])] &&
      pub.reservations == [⟨0, [(1, 0), (2, 0)]⟩] &&
      (pub.release fun _ _ => true).reservations == pub.reservations &&
      (childStep pub 2 rawTake).reservations == pub.reservations) = true := by
  decide +kernel

private def victim : Route := { child1 with capacity := 2, slots := 1, overflow := .oldest }

private def roomy : Route := { child2 with capacity := 2, slots := 2 }

private def lone : Option Grouped := (activateGrouped [] [⟨src, [victim]⟩]).bind fun p => p.2.head?

private def pair : Option Grouped :=
  (activateGrouped [] [⟨src, [victim, roomy]⟩]).bind fun p => p.2.head?

private def full : Nat → Capacity := fun _ => .full

private def evictedFull (s : State) (i : Nat) : Bool :=
  (s.journal i).any fun d => match d with
    | .discarded l => l.cause == .full
    | .forwarded _ => false

/-- Eviction reconciliation regression from checked activations. Single victim: child
1 (capacity `2`, one retention slot, oldest overflow) parks ordinal `0`; a second Publish evicts it
(`discarded`, cause `full`) and parks ordinal `1`, and the ingress itself releases reservation `0`
whose last take became terminal, leaving only reservation `1`. Mixed children: the same eviction
prunes only child 1's take from reservation `0`, which keeps its original ordinal for the still
open sibling take of child 2; once child 2 forwards it, reservation `0` is released. -/
theorem eviction_reconciled_regression :
    lone.any (fun g =>
      let g1 := ingestGrouped g pubFrame full (some 0) .worker {}
      let g2 := ingestGrouped g1 pubFrame full (some 0) .worker {}
      g1.reservations == [⟨0, [(1, 0)]⟩] &&
      g2.reservations == [⟨1, [(1, 1)]⟩] &&
      g2.states.all (fun x => evictedFull x.2 0 && (x.2.journal 1).isNone)) &&
    pair.any (fun g =>
      let p1 := ingestGrouped g pubFrame full (some 0) .worker {}
      let p2 := ingestGrouped p1 pubFrame full (some 0) .worker {}
      let p3 := childStep (childStep p2 2 (start 0)) 2 (done 0)
      p1.reservations == [⟨0, [(1, 0), (2, 0)]⟩] &&
      p2.reservations == [⟨0, [(2, 0)]⟩, ⟨1, [(1, 1), (2, 1)]⟩] &&
      p2.states.map (fun x => (evictedFull x.2 0, (x.2.journal 0).isNone)) ==
        [(true, false), (false, true)] &&
      p3.reservations == [⟨1, [(1, 1), (2, 1)]⟩]) = true := by
  decide +kernel

end W0DFanout

/-- Regression: timer accesses without completed passes trip the monitor; a completed pass of
the current incarnation keeps it open; a delayed pass of the previous incarnation after a
restart is ignored. -/
theorem passMonitor_regression :
    let p : PassMonitor := ⟨1, 0, 10, none, 0, false⟩
    (p.run [.access 1, .access 1, .observe (some 11)]).stalled = true ∧
    (p.run [.passCompleted 1 10, .observe (some 11)]).stalled = false ∧
    (p.run [.restart 2 5, .passCompleted 1 6]).passes = 0 ∧
    (p.run [.restart 2 5, .passCompleted 2 6]).passes = 1 := by
  decide

namespace Fenced

private def clock : PassMonitor := ⟨1,0,10,none,0,false⟩

private def path : Transit := ⟨3,4,10,5,[1]⟩

private def edge : Edge := ⟨1,2,0,3⟩

private def waiting : Drain := ⟨[edge],3,false,false,[1],[2],0,none⟩

#guard (supervised clock 0 (.passCompleted 1 11)).1.stalled

#guard !(supervised clock 0 (.passCompleted 1 10)).1.stalled

#guard reserveRoute [] 1 0 edge == none && reserveRoute [] 1 1 edge == some [edge]

#guard reserveRoute [edge] 2 2 ⟨2,1,1,4⟩ == none

#guard responder 2 1 1 2 15 0 0 1 true path []

#guard !responder 2 1 1 3 15 0 0 1 true path []

#guard !responder 2 1 1 2 16 0 0 1 true path []

#guard !responder 2 1 1 2 15 0 0 1 true path [(3,4)]

#guard (removeRoute waiting 3 7 true).wake && (removeRoute waiting 3 7 true).final == none

#guard removeRoute waiting 2 7 true == waiting

#guard disposition (some (.failed .dataLoss)) true == .unknownConfirmation

#guard translateBody 8 2 [(8,2)] (.serialized 8 [1]) (fun b => some (b,[1])) == none

private def sampleRoute : Route := {id := 1, source := ⟨"a",1,1,1,32768⟩}

#guard
  let g : Grouped := {group := ⟨sampleRoute.source,[sampleRoute]⟩,states := [(sampleRoute,{})]}
  let f : Frame := {id := ⟨28672,9223372036854775808⟩,kind := .notification,
                    source := sampleRoute.source}
  let t := stagePhysical g f (fun _ => .available) none .worker {}
  t.refused == 1 && t.reservations.isEmpty && t.states.all (fun x => x.2.next == 0)

private def discardedAtIngress : Grouped :=
  let g : Grouped := {group := ⟨sampleRoute.source,[sampleRoute]⟩,states := [(sampleRoute,{})]}
  let expired : Frame := {id := ⟨28672,9223372036854775808⟩,kind := .publish,
                          source := sampleRoute.source,ttl := 2}
  ingestPhysical g expired (fun _ => .available) (some 3) .worker {}

#guard discardedAtIngress.reservations == [⟨0,[(1,0)]⟩] &&
  discardedAtIngress.states.any (fun x => counter x.2 .expired == 1 && x.2.occupied == [0])

#guard (workerPhysical discardedAtIngress 1 {event := .release 0}).reservations.isEmpty

private def holding (owners : List Nat) : Grouped :=
  let lost : Final := .discarded ⟨1,.routeUnauthorized,.worker,none,none⟩
  { group := ⟨sampleRoute.source,[sampleRoute]⟩, next := 1, reservations := [⟨0,[(1,0)]⟩],
    states := [(sampleRoute,{occupied := owners, journal := fun _ => some lost})] }

#guard (holding [0]).reconcile.reservations == []

#guard (reconcilePhysical (holding [0])).reservations == [⟨0,[(1,0)]⟩]

#guard (reconcilePhysical (holding [])).reservations == []

private def auth : Mandate := ⟨2,3,3,true,0,2⟩

#guard openReverse auth [] path 2 0 1 1 2 9 1 == some [⟨path,3,2,0,15,none⟩]

#guard openReverse auth [] path 2 0 1 1 2 9 0 == none

#guard openReverse auth [⟨path,3,2,0,15,some .unavailable⟩] path 2 1 2 2 2 15 0 == none

#guard openReverse auth [] path 3 0 1 1 2 9 1 == none

private def drained := removeRoute {waiting with reverse := [], physical := []} 3 7 true

#guard refreshRoutes [edge] [] true 1 1 3 4 2 2 drained == []

#guard refreshRoutes [edge] [] true 1 1 3 4 2 2 {drained with generation := 2} == [edge]

#guard refreshRoutes [edge] [] true 1 1 3 4 2 2 {drained with directory := []} == [edge]

#guard refreshRoutes [edge] [] true 1 1 2 3 2 2 waiting == [edge]

#guard refreshRoutes [edge] [edge,⟨2,1,1,3⟩] true 1 1 2 3 2 2
  {waiting with reverse := [],physical := []} == [edge]

#guard
  let advanced := supervised clock 0 (.passCompleted 1 5)
  !advanced.1.stalled && advanced.2 == 5 &&
  (supervised advanced.1 advanced.2 (.passCompleted 1 0)).1.stalled &&
  (supervised advanced.1 advanced.2 (.passCompleted 1 0)).2 == 5 &&
  supervised advanced.1 advanced.2 (.passCompleted 1 0) ==
    supervised advanced.1 advanced.2 (.observe (some 0)) &&
  (supervised advanced.1 advanced.2 (.passCompleted 1 0)).1.stalled ==
    (pumpPass sampleRoute {} 1 [] advanced.1 advanced.2 0).2.1.stalled &&
  supervised advanced.1 advanced.2 (.passCompleted 0 0) == advanced

end Fenced

end Streamer

end Execution

end UPProtocol
