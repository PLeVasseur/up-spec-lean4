-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Thm.Execution.Subscription

/-!
# Executable ground tests and concrete regressions for `UPProtocol.Thm.Execution.Subscription`

Relocated from `UPProtocol.Thm.Execution.Subscription` so `UPProtocol/Thm/` holds strictly symbolic parameterized theorems.
-/

namespace UPProtocol

namespace Execution

namespace Subscription

/-- Default decoding and confirmation-only code points follow the descriptor. -/
theorem invalid_status_witness :
    decode .v3 none = some .off ∧ decode .v4 none = none ∧
    decode .v3 (some 3) = none ∧ decode .v4 (some 4) = none := by decide

private def v3 : Policy := { version := .v3 }

private def dflt : Policy := {}

private def shared : List Event := [.join 1 {}, .peer 0, .join 2 {}]

private def cancel : List Event := shared ++ [.leave 1, .peer 1, .reply 0 (Reply.ok v3 .active)]

/-- Both orderings ignore the superseded reply. A repeat restores coverage. -/
theorem shared_teardown :
    let early := shared ++ [.leave 1, .reply 0 (Reply.ok v3 .active), .peer 1]
    let again := [Event.reply 1 .confirmed, .join 2 {}, .peer 2, .reply 2 (Reply.ok v3 .active)]
    (run v3 cancel).read 2 = .pending ∧ (run v3 cancel).peer = none ∧
    (run v3 early).read 2 = .pending ∧ (run v3 (cancel ++ again)).read 2 = .active ∧
    (run v3 (early ++ again)).peer = some {} := by decide

/-- A nonmember NEVER stops a pending v3 subscription, while a genuine pending member
still sends one stop even with survivors. -/
theorem nonmember_stop :
    sends (run v3 [.join 1 {}, .leave 9]) = [(.start, 0)] ∧
    sends (run v3 (shared ++ [.leave 9])) = [(.start, 0)] ∧
    sends (run v3 [.join 1 {}, .join 2 {}, .leave 1]) = [(.start, 0), (.stop, 1)] := by decide

/-- The v4 operational guard protects a second pending client. -/
theorem shared_v4 :
    (run {} (shared ++ [.leave 1])).next = 1 ∧
    (run {} (shared ++ [.leave 1])).read 2 = .pending := by decide

/-- Only the single current Subscribe attempt is live; a superseded start NEVER
decides status or retries. -/
theorem single_current_attempt :
    let slow : Options := { period := some 100 }
    let fast : Options := { period := some 10 }
    let tr : List Event := [.join 1 slow, .join 2 fast]
    (run {} tr).calls.map Call.id = [1] ∧
    (run {} (tr ++ [.reply 1 (Reply.ok dflt .off), .reply 0 (Reply.ok dflt .active)])).read 2 =
      .off := by decide

/-- A new demand restarts an idle attempt after failure. Malformed success grants no resend. -/
theorem idle_pending :
    let s := run {} [.join 1 {}, .reply 0 .failure, .join 2 {}]
    s.status = .pending ∧ s.next = 2 ∧
      (run {} [.join 1 {}, .reply 0 (.success none (some dflt.topic)), .recover]).next = 1 := by
  decide

/-- Refusal keeps a row; removing it under the established-only policy sends no stop. -/
theorem refused_last :
    let es := [Event.join 1 {}, .reply 0 (Reply.ok dflt .off)]
    (run {} es).holders.length = 1 ∧ (run {} (es ++ [.leave 1])).next = 1 := by decide

/-- Two subscribers share the faster upstream rate beyond the first local expiry. -/
theorem mixed_expiry :
    let es := [Event.join 1 { expiry := some 4, period := some 20 }, .peer 0,
      .reply 0 (Reply.ok dflt .active), .join 2 { expiry := some 8, period := some 50 }, .tick 5]
    (run {} es).peer = some { period := some 20 } ∧ (run {} es).next = 1 ∧
    (run {} es).read 1 = .off ∧ (run {} es).read 2 = .active := by decide

/-- Same-host bridging is local unless deployment selects a distinct peer instance. -/
theorem shared_service :
    let p : Policy := { host := "b", sameNetwork := false }
    (run p [.join 1 {}]).next = 0 ∧
    (run { p with peerInstance := 2 } [.join 1 {}]).next = 1 ∧
    relay .v4 "b" 1 1 p.topic .start {} = none := by decide

/-- An explicit leave ends holder traffic but retaining the observer role still emits. -/
theorem dual_role :
    let s := run {} [.watch 1, .join 1 {}, .leave 1]
    let key : Uri := ⟨"a", 1, 1, 1, 0⟩
    let c : Change := ⟨({} : Policy).topic, ⟨1, key, {}⟩, .off⟩
    ((logical s).reverse.take 4).reverse =
      [.publish c, .observeUri key c, .sent ⟨1, 1, .stop, 300000, {}, .live, 1, 300000⟩,
      .ok] ∧ wireSends s = [0, 1] := by decide

/-- A valid subscription cannot put subscriber identity in either v3 request payload. -/
theorem subscriber_comment_witness :
    let u := v3.topic
    (fields .v3 u .start {}).map UPProtocol.Basics.Field.tag = [1] ∧
    (fields .v3 u .stop {}).map UPProtocol.Basics.Field.tag = [1] ∧
    (relay .v3 "a" 1 2 u .start {}).map Relay.source = some ⟨"a", 0, 1, 3, 0⟩ := by
  decide

/-- An additional ordinary holder goes directly from absent to active, with no extra send. -/
theorem diagram_witness :
    let s := run {} [.join 1 {}, .reply 0 (Reply.ok dflt .active)]
    s.read 2 = .off ∧ (join {} s 2 {}).read 2 = .active ∧ (join {} s 2 {}).next = 1 := by
  decide

/-- A holder joining while a sufficient current Subscribe attempt is live
and within its due time is told pending, never off, and no extra Subscribe is sent. -/
theorem join_live_attempt :
    let tr : List Event := [.join 1 {}, .leave 1, .join 1 {}, .join 2 {}, .reply 1 .confirmed]
    (run {} tr).status = .pending ∧ (run {} (tr ++ [.join 3 {}])).read 3 = .pending ∧
      (sends (run {} (tr ++ [.join 3 {}]))).length = (sends (run {} tr)).length := by
  decide

/--  (`oldStatus`, `currentOnly`, `oldRetry`, `oldV3`, `expiredJoin`):
1. Superseded v4 start 0 cannot activate holder 2 after current start 1 was refused.
2. Superseded start 0 cannot trigger a retry (`next = 2`, not `3`).
3. Superseded v3 finite-grant start 0 cannot activate holder 2.
4. A join strictly past `due` (`300001 > 300000`) cannot reuse the expired live start and issues
   a fresh start (`next = 2`). -/
theorem superseded_starts_and_expired_join :
    let slow : Options := { period := some 100 }
    let fast : Options := { period := some 10 }
    let two : List Event := [.join 1 slow, .join 2 fast]
    let sweep : List Event := [.tick 300001, .timer 0, .queue 0, .retry 0]
    (run {} (two ++ [.reply 1 (Reply.ok dflt .off), .reply 0 (Reply.ok dflt .active)])).read 2 =
      .off ∧
    (run {} (two ++ [.reply 1 (Reply.ok dflt .active)] ++ sweep)).next = 2 ∧
    (run { v3 with indefinite := false }
      [.join 1 { expiry := some 20 }, .join 2 {}, .reply 0 (Reply.ok v3 .active)]).read 2 =
      .pending ∧
    (run {} [.join 1 {}, .tick 300001, .join 2 {}]).next = 2 := by decide

/--  (`lastExpired`, `pendingExpired`, `remaining`, plus v3 & finite
upstream controls):
1. When the last v4 holder expires with an active indefinite upstream grant, ONE stop is sent
   and applying it closes peer interest (`peer = none`).
2. When the last v4 holder expires while a start is pending, ONE stop is sent.
3. When a surviving holder remains (or in v3, or when upstream finite expiry already ended),
   no stop is sent. -/
theorem last_v4_expiry_sends_stop :
    let expAct := run {} [.join 1 { expiry := some 5 }, .peer 0,
      .reply 0 (Reply.ok dflt .active), .tick 6]
    let expPend := run {} [.join 1 { expiry := some 5 }, .tick 6]
    let expRem := run {} [.join 1 { expiry := some 5 }, .join 2 {}, .tick 6]
    let expFinite := run { indefinite := false } [.join 1 { expiry := some 5 }, .peer 0,
      .reply 0 (Reply.ok dflt .active), .tick 6]
    expAct.holders = [] ∧ sends expAct = [(.start, 0), (.stop, 1)] ∧
    (step {} expAct (.peer 1)).peer = none ∧
    sends expPend = [(.start, 0), (.stop, 1)] ∧
    sends expRem = [(.start, 0)] ∧
    sends expFinite = [(.start, 0)] := by decide

/--  (`resetOrder` + all three v4 unordered-peer repairs):
1. Under `orderedPeer = true`, transport ordering survives `reset`, so pre-reset stop 1 CANNOT
   delete post-reset confirmed grant 2 (`peer = some {}`).
2. Under `orderedPeer = false`:
   Repair 1: confirmation of superseded stop 1 while holder 2 remains triggers fresh start 3.
   Repair 2: late attributable `SUBSCRIBED` to superseded start 0 after confirmed stop 1 with
     no holders triggers repair stop 2.
   Repair 3: first attributable `SUBSCRIBED` to superseded weaker start 0 triggers ONE repair
     start 2; a duplicate reply to start 0 triggers NO second repair; a mismatched echoed topic
     triggers NO repair. -/
theorem reset_transport_order_and_unordered_repairs :
    let crossed := run {} [.join 1 {}, .leave 1, .reset 0, .join 2 {}, .peer 2,
      .reply 2 (Reply.ok dflt .active), .peer 1]
    let unord : Policy := { orderedPeer := false }
    let rep1 := run unord [.join 1 {}, .leave 1, .join 2 {}, .reply 1 .confirmed]
    let rep2 := run unord [.join 1 {}, .leave 1, .reply 1 .confirmed,
      .reply 0 (Reply.ok unord .active)]
    let slow : Options := { period := some 100 }
    let fast : Options := { period := some 10 }
    let rep3 := run unord [.join 1 slow, .join 2 fast,
      .reply 0 (Reply.ok unord .active), .reply 0 (Reply.ok unord .active)]
    let badEcho := run unord [.join 1 slow, .join 2 fast,
      .reply 0 (.success (some (tag .v4 .active)) none)]
    crossed.peer = some {} ∧ crossed.read 2 = .active ∧
    sends rep1 = [(.start, 0), (.stop, 1), (.start, 2), (.start, 3)] ∧
    sends rep2 = [(.start, 0), (.stop, 1), (.stop, 2)] ∧
    sends rep3 = [(.start, 0), (.start, 1), (.start, 2)] ∧
    sends badEcho = [(.start, 0), (.start, 1)] := by decide

/--  (`invalidPolicy`, echoed topic validation, off-grid timestamp):
1. With `peerInstance:= 0`, `issue` refuses encoding, queues NO transit packet, leaves
   `peer = none`, emits `wireSends = []` and `sends = []`, and `runChecked` returns
   `.error.invalidArgument`.
2. A reply with omitted or mismatched `echoedTopic` logs `.protocolError` and does not activate.
3. `decodeTimestamp` accepts whole-millisecond timestamps and rejects off-grid nanos (`500`). -/
theorem relay_gated_echo_and_timestamp :
    let badPol : Policy := { peerInstance := 0 }
    let sBad := run badPol [.join 1 {}, .peer 0]
    let sNoEcho := run {} [.join 1 {}, .reply 0 (.success (some (tag .v4 .active)) none)]
    sBad.peer = none ∧ wireSends sBad = [] ∧ sends sBad = [] ∧
    (match runChecked badPol [.join 1 {}] with
     | .error .invalidArgument => true
     | _ => false) = true ∧
    sNoEcho.read 1 = .pending ∧ sNoEcho.log.getLast? = some .protocolError ∧
    decodeTimestamp 1 5000000 = some 1005 ∧
    decodeTimestamp 1 500 = none ∧ decodeTimestamp (-1) 0 = none := by decide

/--  (`sharedRate`):
on a shared-instance cross-transport topic (`host = "b"`, `sameNetwork = false`,
`localInstance = peerInstance = 1`), `remote = false` (zero self-RPCs!) while
`remoteForwarding = true`, so sampling honors the 100 ms period (`count = 1`, not `2`). -/
theorem shared_instance_cross_transport_sampling :
    let p : Policy := { host := "b", sameNetwork := false }
    let slow : Options := { period := some 100 }
    let s := run p [.join 1 slow, .sample, .tick 1, .sample]
    p.remote = false ∧ p.remoteForwarding ⟨"b", 1, 1, 1, 0⟩ = true ∧
    s.next = 0 ∧ s.log.count (.sampled 1) = 1 := by decide

/-- (`req~usubscription-v3-subscribe-remote-response~2`,
`req~usubscription-v3-subscribe-remote-topic-mismatch-ignored~2`,
`req~usubscription-v3-malformed-remote-reply-no-retry-change~1`):
1. Matching-topic `SUBSCRIBED` confirms; matching-topic present empty `status: {}` (`none`)
   is an admissible v3 refusal (`UNSUBSCRIBED`) that stops retry.
2. Absent `status` (`.malformed`), absent `topic`, wrong `topic`, `UNSUBSCRIBE_PENDING` (`3`),
   and unrecognized enum (`99`) log `.protocolError`, apply no status, and leave the v3
   timeout-retry decision unchanged. -/
theorem v3_remote_response_and_malformed_retry_preserved :
    let other : Uri := { v3.topic with resource := 32769 }
    let retryTail : List Event := [.tick 300001, .timer 0, .queue 0, .retry 0]
    let okSub := run v3 [.join 1 {}, .reply 0 (Reply.ok v3 .active)]
    let okRef := run v3 ([.join 1 {}, .reply 0 (.success none (some v3.topic))] ++ retryTail)
    let malAbsentStatus := run v3 ([.join 1 {}, .reply 0 .malformed] ++ retryTail)
    let malAbsentTopic := run v3
      ([.join 1 {}, .reply 0 (.success (some (tag .v3 .active)) none)] ++ retryTail)
    let malWrongTopic := run v3
      ([.join 1 {}, .reply 0 (.success (some (tag .v3 .active)) (some other))] ++ retryTail)
    let malCmdState := run v3
      ([.join 1 {}, .reply 0 (.success (some 3) (some v3.topic))] ++ retryTail)
    let malUnknown := run v3
      ([.join 1 {}, .reply 0 (.success (some 99) (some v3.topic))] ++ retryTail)
    okSub.read 1 = .active ∧
    okRef.read 1 = .off ∧ sends okRef = [(.start, 0)] ∧
    malAbsentStatus.read 1 = .pending ∧ malAbsentStatus.log.contains .protocolError ∧
      sends malAbsentStatus = [(.start, 0), (.start, 1)] ∧
    malAbsentTopic.read 1 = .pending ∧ malAbsentTopic.log.contains .protocolError ∧
      sends malAbsentTopic = [(.start, 0), (.start, 1)] ∧
    malWrongTopic.read 1 = .pending ∧ malWrongTopic.log.contains .protocolError ∧
      sends malWrongTopic = [(.start, 0), (.start, 1)] ∧
    malCmdState.read 1 = .pending ∧ sends malCmdState = [(.start, 0), (.start, 1)] ∧
    malUnknown.read 1 = .pending ∧ sends malUnknown = [(.start, 0), (.start, 1)] := by decide

#guard (run v3 [.join 1 {}, .reply 0 (.success (some (tag .v3 .active)) none)]).read 1 = .pending

#guard sends (run v3 [.join 1 {}, .reply 0 (.success (some (tag .v3 .active)) none),
  .tick 300001, .timer 0, .queue 0, .retry 0]) = [(.start, 0), (.start, 1)]

/-- (`req~usubscription-v3-pending-cancel-stop-required-with-survivor~1`):
When a pending v3 holder cancels while another pending holder survives silently, the resulting
remote `Unsubscribe` retries on every unanswered timeout until positively confirmed, superseded
by a newer command, or cleared by `Reset()`, while an answered failure neither confirms nor
triggers timeout retry. -/
theorem v3_pending_cancel_stop_retries_with_survivor :
    let base : List Event := [.join 1 {}, .join 2 {}, .leave 1]
    let r1 : List Event := base ++ [.tick 300001, .timer 1, .queue 1, .retry 1]
    let r2 : List Event := r1 ++ [.tick 600002, .timer 2, .queue 2, .retry 2]
    let confirmed := run v3 (r2 ++ [.reply 3 .confirmed,
        .tick 900003, .timer 3, .queue 3, .retry 3])
    let superseded := run v3 (r1 ++ [.join 2 {}, .tick 600002, .timer 2, .queue 2, .retry 2])
    let resetDone := run v3 (r1 ++ [.reset 0, .tick 600002, .timer 2, .queue 2, .retry 2])
    let failed := run v3 (base ++ [.reply 1 .failure, .tick 300001, .timer 1, .queue 1, .retry 1])
    sends (run v3 r1) = [(.start, 0), (.stop, 1), (.stop, 2)] ∧
    (run v3 r1).read 2 = .pending ∧
    sends (run v3 r2) = [(.start, 0), (.stop, 1), (.stop, 2), (.stop, 3)] ∧
    confirmed.debt = false ∧ confirmed.read 2 = .pending ∧
      sends confirmed = [(.start, 0), (.stop, 1), (.stop, 2), (.stop, 3)] ∧
    sends superseded = [(.start, 0), (.stop, 1), (.stop, 2), (.start, 3)] ∧
    resetDone.debt = false ∧ resetDone.calls = [] ∧
    failed.debt = true ∧ sends failed = [(.start, 0), (.stop, 1)] := by decide

#guard sends (run v3 [.join 1 {}, .join 2 {}, .leave 1,
  .tick 300001, .timer 1, .queue 1, .retry 1]) = [(.start, 0), (.stop, 1), (.stop, 2)]

/-- (`req~usubscription-v3-subscribe-remote-no-duplicate~1`,
`dsn~usubscription-v3-state-machine-remote-subscribe-reused~2`,
`req~usubscription-v3-remote-coverage-extend~2`):
1. After a finite v3 holder expires under a confirmed indefinite peer grant (`holders = []`), a
   subsequent join reuses the confirmed grant directly to `.active` with zero duplicate send.
2. When a finite peer grant itself has expired, a subsequent join sends a fresh `Subscribe`.
3. While a covering replacement `Subscribe` is in flight, a joiner covered by the replacement
   joins in `.pending` without duplicating the replacement or directly reusing the superseded
   shorter grant. -/
theorem v3_confirmed_grant_reused_after_empty_holders :
    let v3Fin : Policy := { v3 with indefinite := false }
    let reused := run v3 [.join 1 { expiry := some 5 }, .peer 0,
      .reply 0 (Reply.ok v3 .active), .tick 6, .join 2 { expiry := some 20 }]
    let expiredPeer := run v3Fin [.join 1 { expiry := some 5 }, .peer 0,
      .reply 0 (Reply.ok v3Fin .active), .tick 6, .join 2 { expiry := some 20 }]
    let run1 := run v3Fin [.join 1 { expiry := some 5 }, .reply 0 (Reply.ok v3Fin .active),
      .join 2 { expiry := some 15 }, .join 3 { expiry := some 12 }]
    reused.read 2 = .active ∧ sends reused = [(.start, 0)] ∧ reused.peer = some {} ∧
    expiredPeer.read 2 = .pending ∧ sends expiredPeer = [(.start, 0), (.start, 1)] ∧
    run1.read 3 = .pending ∧ sends run1 = [(.start, 0), (.start, 1)] := by decide

#guard (run v3 [.join 1 { expiry := some 5 }, .peer 0, .reply 0 (Reply.ok v3 .active),
  .tick 6, .join 2 {}]).read 2 = .active

#guard sends (run v3 [.join 1 { expiry := some 5 }, .peer 0, .reply 0 (Reply.ok v3 .active),
  .tick 6, .join 2 {}]) = [(.start, 0)]

/-- (`req~usubscription-v4-remote-stale-start-repair~3`,
`req~usubscription-v4-remote-stale-weaker-start-repair~2`,
`req~usubscription-v4-remote-stale-nonqualifying-no-repair-send~2`):
1. `answeredSuperseded` gates duplicate Repair 3 weaker-start sends ONLY and NEVER suppresses
   Repair 2 no-client withdrawal — including after prior Repair 3, after current-attempt
   completion, or on repeated duplicate `SUBSCRIBED` replies within `D`.
2. Non-qualifying replies (wrong topic, omitted topic, failure, inadmissible status) trigger zero
   repairs and do not prevent a subsequent first qualifying weaker-start repair.
3. Unattributable replies (omitted/wrong topic, `t > D`, post-`Reset()`)
   trigger zero withdrawals. -/
theorem v4_unordered_withdrawal_not_suppressed_by_answered_superseded :
    let unord : Policy := { orderedPeer := false }
    let other : Uri := { unord.topic with resource := 32769 }
    let slow : Options := { period := some 100 }
    let fast : Options := { period := some 10 }
    -- S0 triggers Repair 3 while tracked, duplicate suppressed; then all cancel + stop confirms,
    -- and duplicate S0 SUBSCRIBED within D MUST still trigger Repair 2 withdrawal!
    let r3ThenR2 := run unord [.join 1 slow, .join 2 fast, .reply 1 (Reply.ok unord .active),
      .reply 0 (Reply.ok unord .active), .reply 0 (Reply.ok unord .active),
      .reply 2 (Reply.ok unord .active), .leave 1, .leave 2, .reply 3 .confirmed,
      .reply 0 (Reply.ok unord .active)]
    -- Repeated duplicate S0 SUBSCRIBED after withdrawal stop confirms withdraws again.
    let dupR2 := run unord [.join 1 {}, .leave 1, .reply 1 .confirmed,
      .reply 0 (Reply.ok unord .active), .reply 2 .confirmed, .reply 0 (Reply.ok unord .active)]
    -- S0 answered as current, then cancel + confirm, then duplicate S0 SUBSCRIBED withdraws.
    let answeredThenR2 := run unord [.join 1 {}, .reply 0 (Reply.ok unord .active), .leave 1,
      .reply 1 .confirmed, .reply 0 (Reply.ok unord .active)]
    -- Non-qualifying replies do not pollute `answeredSuperseded` before first qualifying Repair 3.
    let nonQualThenR3 := run unord [.join 1 slow, .join 2 fast, .reply 1 (Reply.ok unord .active),
      .reply 0 (.success (some (tag .v4 .active)) none),
      .reply 0 (.success (some (tag .v4 .active)) (some other)),
      .reply 0 .failure,
      .reply 0 (.success (some 0) (some unord.topic)),
      .reply 0 (Reply.ok unord .active),
      .reply 0 (Reply.ok unord .active)]
    -- Unattributable withdrawal controls: wrong topic, omitted topic, t > D, post-Reset.
    let ctrlBase : List Event := [.join 1 {}, .leave 1, .reply 1 .confirmed]
    let ctrlWrong := run unord
      (ctrlBase ++ [.reply 0 (.success (some (tag .v4 .active)) (some other))])
    let ctrlOmit := run unord
      (ctrlBase ++ [.reply 0 (.success (some (tag .v4 .active)) none)])
    let ctrlLate := run unord
      (ctrlBase ++ [.tick 300001, .reply 0 (Reply.ok unord .active)])
    let ctrlReset := run unord
      (ctrlBase ++ [.reset 0, .reply 0 (Reply.ok unord .active)])
    sends r3ThenR2 = [(.start, 0), (.start, 1), (.start, 2), (.stop, 3), (.stop, 4)] ∧
    sends dupR2 = [(.start, 0), (.stop, 1), (.stop, 2), (.stop, 3)] ∧
    sends answeredThenR2 = [(.start, 0), (.stop, 1), (.stop, 2)] ∧
    sends nonQualThenR3 = [(.start, 0), (.start, 1), (.start, 2)] ∧
    sends ctrlWrong = [(.start, 0), (.stop, 1)] ∧
    sends ctrlOmit = [(.start, 0), (.stop, 1)] ∧
    sends ctrlLate = [(.start, 0), (.stop, 1)] ∧
    sends ctrlReset = [(.start, 0), (.stop, 1)] := by decide

#guard sends (run { orderedPeer := false } [.join 1 {}, .leave 1, .reply 1 .confirmed,
  .reply 0 (Reply.ok { orderedPeer := false } .active), .reply 2 .confirmed,
  .reply 0 (Reply.ok { orderedPeer := false } .active)]) =
  [(.start, 0), (.stop, 1), (.stop, 2), (.stop, 3)]

/-- Subscription repair
(`def~usubscription-v4-remote-reply-correlation-retention~2`,
`req~usubscription-v4-remote-correlation-record-retained~1`,
`req~usubscription-v4-remote-unattributable-reply-ignored~1`,
`def~usubscription-v4-unsubscribe-positive-confirmation~3`,
`req~usubscription-v4-remote-stop-settled-once~1`,
`req~usubscription-v4-remote-stop-pending-marker~1`,
`req~usubscription-v4-remote-stale-stop-duplicate-no-repair-send~1`,
`req~usubscription-v4-remote-unsubscribe-late-expired-no-settle~2`):
1. Stop retry `U2` retains `U1`'s logical stop command identity `cmdId`.
2. With `D1 = 360000` (6 min) and 5-min retry timer (`300000`), eligible `U1`-first `OK` at
   `t = 330000` or at exact boundary `t = 360000` settles `L1` once, clears `debt`, cancels `U2`,
   triggers ONE stale-stop repair if superseded on an unordered peer,
   and suppresses duplicate `U2` `OK`.
3. `U2`-first `OK` settles `L1` once and suppresses a timely `U1` duplicate at `t ≤ D1`.
4. Wire `OK` for `U1` strictly past `D1` (`360001`), after an earlier terminal `.failure` on `U1`,
   or after authorized `Reset()` cannot settle `L1` and triggers zero repairs.
5. Two distinct logical stops keep `debt = true` until BOTH settle.
6. Post-timeout weaker start `S0` retains attribution through `D0 = 360000` inclusive (repair once
   at `360000`, ignored at `360001`). -/
theorem v4_stop_logical_identity_and_retention_bound :
    let p : Policy := { orderedPeer := false, rpcTimeout := some 360000 }
    let retryStop : List Event :=
      [.join 1 {}, .leave 1, .tick 300001, .timer 1, .queue 1, .retry 1]
    let stRetry := run p retryStop
    -- Eligible U1-first at exact boundary t = D1 = 360000 after S_new (id 3), then duplicate U2 OK.
    let u1First := run p (retryStop ++ [.join 2 {}, .tick 360000, .reply 1 .confirmed,
      .reply 2 .confirmed])
    -- U2-first, then timely U1 duplicate at t = 350000 <= D1.
    let u2First := run p (retryStop ++ [.join 2 {}, .tick 350000, .reply 2 .confirmed,
      .reply 1 .confirmed])
    -- Expired U1 wire OK at t = 360001 > D1 cannot settle L1; U2 then settles once.
    let u1Expired := run p (retryStop ++ [.tick 360001, .reply 1 .confirmed])
    -- Earlier terminal failure on U1 before D1 precludes later U1 wire OK before D1 from settling.
    let u1TermFail := run p [.join 1 {}, .leave 1, .tick 100000, .reply 1 .failure,
      .tick 200000, .reply 1 .confirmed]
    -- Authorized Reset clears debt and makes both U1 and U2 OKs unattributable.
    let afterReset := run p (retryStop ++ [.reset 0, .join 2 {}, .reply 1 .confirmed,
      .reply 2 .confirmed])
    -- Two distinct logical stops L1 (id 1) and L2 (id 3): settling L1 leaves L2 pending.
    let twoStopsMid := run p [.join 1 {}, .leave 1, .join 2 {}, .leave 2, .reply 1 .confirmed]
    let twoStopsAll := run p [.join 1 {}, .leave 1, .join 2 {}, .leave 2, .reply 1 .confirmed,
      .reply 3 .confirmed]
    -- Post-timeout weaker start S0 retains attribution at t = D0 = 360000, ignored at 360001.
    let slow : Options := { period := some 100 }
    let fast : Options := { period := some 10 }
    let postTimeoutBase : List Event := [.join 1 slow, .tick 300001, .timer 0, .queue 0, .retry 0,
      .join 2 fast, .reply 2 (Reply.ok p .active)]
    let postTimeoutAtD := run p (postTimeoutBase ++ [.tick 360000,
      .reply 0 (Reply.ok p .active), .reply 0 (Reply.ok p .active)])
    let postTimeoutPastD := run p (postTimeoutBase ++ [.tick 360001,
      .reply 0 (Reply.ok p .active)])
    stRetry.stopCmdOf 1 = some 0 ∧ stRetry.stopCmdOf 2 = some 0 ∧
    u1First.debt = false ∧
      sends u1First = [(.start, 0), (.stop, 1), (.stop, 2), (.start, 3), (.start, 4)] ∧
    u2First.debt = false ∧
      sends u2First = [(.start, 0), (.stop, 1), (.stop, 2), (.start, 3), (.start, 4)] ∧
    u1Expired.debt = true ∧
    u1TermFail.debt = true ∧
    afterReset.debt = false ∧
      sends afterReset = [(.start, 0), (.stop, 1), (.stop, 2), (.start, 3)] ∧
    twoStopsMid.debt = true ∧ twoStopsMid.lastStopConfirmed = false ∧
    twoStopsAll.debt = false ∧ twoStopsAll.lastStopConfirmed = true ∧
    sends postTimeoutAtD = [(.start, 0), (.start, 1), (.start, 2), (.start, 3)] ∧
    sends postTimeoutPastD = [(.start, 0), (.start, 1), (.start, 2)] := by decide

#guard (run { orderedPeer := false, rpcTimeout := some 360000 }
  [.join 1 {}, .leave 1, .tick 300001, .timer 1, .queue 1, .retry 1,
   .tick 360000, .reply 1 .confirmed]).debt = false

#guard (run { orderedPeer := false, rpcTimeout := some 360000 }
  [.join 1 {}, .leave 1, .tick 300001, .timer 1, .queue 1, .retry 1,
   .tick 360001, .reply 1 .confirmed]).debt = true

/-- (`req~usubscription-v4-remote-last-expiry-release~1`):
When a confirmed upstream grant survives a failed or malformed replacement `Subscribe`, expiring
the last holder still issues ONE remote `Unsubscribe` that clears peer interest, whereas an
explicit refusal (`UNSUBSCRIBED`) sends no stop. -/
theorem v4_failed_replacement_releases_residual_peer_grant :
    let slow : Options := { expiry := some 10, period := some 100 }
    let fast : Options := { expiry := some 10, period := some 10 }
    let failRep := run {} [.join 1 slow, .peer 0, .reply 0 (Reply.ok dflt .active),
      .join 1 fast, .reply 1 .failure, .tick 11]
    let malRep := run {} [.join 1 slow, .peer 0, .reply 0 (Reply.ok dflt .active),
      .join 1 fast, .reply 1 .malformed, .tick 11]
    let finPol : Policy := { indefinite := false }
    let finFail := run finPol [.join 1 { expiry := some 20, period := some 100 }, .peer 0,
      .reply 0 (Reply.ok finPol .active), .join 2 { expiry := some 10, period := some 100 },
      .leave 1, .join 2 { expiry := some 10, period := some 10 }, .reply 1 .failure, .tick 11]
    let refRep := run {} [.join 1 slow, .peer 0, .reply 0 (Reply.ok dflt .active),
      .join 1 fast, .reply 1 (Reply.ok dflt .off), .tick 11]
    sends failRep = [(.start, 0), (.start, 1), (.stop, 2)] ∧
    (step {} failRep (.peer 2)).peer = none ∧
    sends malRep = [(.start, 0), (.start, 1), (.stop, 2)] ∧
    (step {} malRep (.peer 2)).peer = none ∧
    sends finFail = [(.start, 0), (.start, 1), (.stop, 2)] ∧
    (step finPol finFail (.peer 2)).peer = none ∧
    sends refRep = [(.start, 0), (.start, 1)] := by decide

#guard sends (run {} [.join 1 { expiry := some 10, period := some 100 }, .peer 0,
  .reply 0 (Reply.ok dflt .active), .join 1 { expiry := some 10, period := some 10 },
  .reply 1 .failure, .tick 11]) = [(.start, 0), (.start, 1), (.stop, 2)]

/-- (`req~usubscription-v3-fetch-subscribers~2`,
`dsn~usubscription-v3-fetch-subscriptions-unset-request~1`,
`dsn~usubscription-v3-fetch-subscriptions-invalid-subscriber-wildcard~1`,
`req~usubscription-v4-subscriber-filter-normalization~1`,
`req~usubscription-v4-fetch-subscriptions-subscriber-filter~2`):
1. V3 `FetchSubscribers` returns only confirmed `SUBSCRIBED` subscriber URIs (excluding pending
   and tracked refusals, which `FetchSubscriptions` still includes), and rejects invalid/wildcard
   topics and v4 calls.
2. V3 `FetchSubscriptions` rejects `.unset`, invalid subscriber URIs, and wildcard subscriber URIs.
3. V4 `FetchSubscriptions` normalizes empty authority (`""` → `p.host`) on admission and
   `subscriberFilter`, supports wildcard `subscriberFilter` patterns, and rejects invalid URIs. -/
theorem subscriber_uri_queries_and_v3_fetch_subscribers :
    let localShorthand : Uri := ⟨"", 80, 1, 2, 0⟩
    let localCanon : Uri := ⟨"a", 80, 1, 2, 0⟩
    let peerSub : Uri := ⟨"peer", 0, 1, 4, 0⟩
    let anySub : Uri := ⟨"*", 65535, 65535, 255, 65535⟩
    let peerWild : Uri := ⟨"peer", 65535, 65535, 255, 65535⟩
    let invalidSub : Uri := ⟨"a", 80, 0, 2, 0⟩
    let wildAuthSub : Uri := ⟨"*", 80, 1, 2, 0⟩
    let wildTopic : Uri := { v3.topic with instanceId := 65535 }
    let nonTopic : Uri := { v3.topic with resource := 32767 }
    -- V3 FetchSubscribers: pending excluded, refusal excluded, active included, bad topic rejected.
    let v3Pend := run v3 [.joinUri 1 localCanon {}, .fetchSubscribers v3.topic]
    let v3Ref := run v3 [.joinUri 1 localCanon {}, .reply 0 (Reply.ok v3 .off),
      .fetchSubscribers v3.topic]
    let v3Act := run v3 [.joinUri 1 localCanon {}, .reply 0 (Reply.ok v3 .active),
      .fetchSubscribers v3.topic]
    let v3BadTopic := run v3 [.fetchSubscribers wildTopic]
    let v3NonTopic := run v3 [.fetchSubscribers nonTopic]
    let v4FetchSubs := run {} [.fetchSubscribers dflt.topic]
    -- V3 FetchSubscriptions: unset, invalid subscriber, wildcard subscriber rejected;
    -- exact matches.
    let v3Unset := run v3 [.joinUri 1 localCanon {}, .query (.v3 .unset)]
    let v3BadSub := run v3 [.joinUri 1 localCanon {}, .query (.v3 (.subscriberUri invalidSub))]
    let v3WildSub := run v3 [.joinUri 1 localCanon {}, .query (.v3 (.subscriberUri wildAuthSub))]
    let v3MatchSub := run v3 [.joinUri 1 localCanon {}, .query (.v3 (.subscriberUri localCanon))]
    -- V4 FetchSubscriptions: empty-authority normalization, wildcard matching,
    -- invalid filter rejection.
    let v4Setup : List Event := [.joinUri 1 localShorthand {}, .joinUri 2 peerSub {}]
    let v4Norm := run {} (v4Setup ++ [.query (.v4 { subscriberUri := some localShorthand })])
    let v4WildAll := run {} (v4Setup ++ [.query (.v4 { subscriberUri := some anySub })])
    let v4WildPeer := run {} (v4Setup ++ [.query (.v4 { subscriberUri := some peerWild })])
    let v4BadSub := run {} (v4Setup ++ [.query (.v4 { subscriberUri := some invalidSub })])
    v3Pend.log.getLast? = some (.fetchedSubscribers []) ∧
    v3Ref.log.getLast? = some (.fetchedSubscribers []) ∧
    v3Act.log.getLast? = some (.fetchedSubscribers [localCanon]) ∧
    v3BadTopic.log.getLast? = some (.error .invalidArgument) ∧
    v3NonTopic.log.getLast? = some (.error .invalidArgument) ∧
    v4FetchSubs.log.getLast? = some (.error .invalidArgument) ∧
    v3Unset.log.getLast? = some (.error .invalidArgument) ∧
    v3BadSub.log.getLast? = some (.error .invalidArgument) ∧
    v3WildSub.log.getLast? = some (.error .invalidArgument) ∧
    v3MatchSub.log.getLast? = some (.fetched [⟨v3.topic, ⟨1, localCanon, {}⟩, .pending⟩]) ∧
    v4Norm.log.getLast? = some (.fetched [⟨dflt.topic, ⟨1, ⟨"a", 80, 1, 2, 0⟩, {}⟩, .pending⟩]) ∧
    (match v4WildAll.log.getLast? with | some (.fetched rs) => rs.length | _ => 0) = 2 ∧
    v4WildPeer.log.getLast? = some (.fetched [⟨dflt.topic, ⟨2, peerSub, {}⟩, .pending⟩]) ∧
    v4BadSub.log.getLast? = some (.error .invalidArgument) := by decide

#guard (run v3 [.joinUri 1 ⟨"a", 80, 1, 2, 0⟩ {}, .reply 0 (Reply.ok v3 .active),
  .fetchSubscribers v3.topic]).log.getLast? = some (.fetchedSubscribers [⟨"a", 80, 1, 2, 0⟩])

#guard (run v3 [.join 1 {}, .query (.v3 .unset)]).log.getLast? = some (.error .invalidArgument)

#guard (run {} [.joinUri 1 ⟨"", 80, 1, 2, 0⟩ {},
  .query (.v4 { subscriberUri := some ⟨"", 80, 1, 2, 0⟩ })]).log.getLast? =
  some (.fetched [⟨dflt.topic, ⟨1, ⟨"a", 80, 1, 2, 0⟩, {}⟩, .pending⟩])

/-- Canonical v4 caller mutation key (
`def~usubscription-v4-caller-identity~2`, `req~usubscription-v4-caller-identity-source~2`,
`req~usubscription-v4-subscribe~3`, `req~usubscription-v4-unsubscribe~3`):
1. Alias renewal in BOTH spelling orders (`/80/1/2/0` as 1 ↔ `//a/80/1/2/0` as 2) produces ONE
   holder, preserves the prior sampling cursor (`last`), and alias leave leaves zero holders with
   idempotent repeat leave.
2. Distinct authorities with identical local fields (`//a/80/1/2/0` vs `//other/80/1/2/0`) stay
   separate; cancelling `/80/1/2/0` removes only `//a/80/1/2/0`.
3. Reusing numeric handle `1` for `//other/80/1/2/0` is rejected with `InvalidArgument` without
   collapsing distinct callers.
4. Observer registration/unregistration and `FetchSubscriptions` filters honor canonical keys. -/
theorem v4_canonical_caller_key_regression :
    let shortUri : Uri := ⟨"", 80, 1, 2, 0⟩
    let canonUri : Uri := ⟨"a", 80, 1, 2, 0⟩
    let otherUri : Uri := ⟨"other", 80, 1, 2, 0⟩
    let paced : Options := { period := some 100 }
    -- Order 1: shorthand as 1, sample cursor set, then qualified as 2 -> 1 holder, cursor kept.
    let ord1 := run {} [.joinUri 1 shortUri paced, .reply 0 (Reply.ok dflt .active),
      .sample, .tick 1, .joinUri 2 canonUri paced]
    let ord1Left := step {} ord1 (.leaveUri canonUri)
    let ord1Idem := step {} ord1Left (.leaveUri shortUri)
    -- Order 2: qualified as 2, sample cursor set, then shorthand as 1 -> 1 holder, cursor kept.
    let ord2 := run {} [.joinUri 2 canonUri paced, .reply 0 (Reply.ok dflt .active),
      .sample, .tick 1, .joinUri 1 shortUri paced]
    let ord2Left := step {} ord2 (.leaveUri shortUri)
    let ord2Idem := step {} ord2Left (.leave 2)
    -- Distinct authorities with identical local fields stay separate; shorthand cancels local only.
    let twoAuth := run {} [.joinUri 1 canonUri {}, .joinUri 2 otherUri {}]
    let afterLocalLeave := step {} twoAuth (.leaveUri shortUri)
    -- Reusing numeric handle 1 for distinct authority `other` is rejected.
    let rebind := run {} [.joinUri 1 canonUri {}, .joinUri 1 otherUri {}]
    -- Observer aliases deduplicate and cancel across spellings; filters match canonical key.
    let obs := run {} [.watchUri shortUri, .watchUri canonUri, .joinUri 1 canonUri {}]
    let obsOff := step {} obs (.unwatchUri shortUri)
    let qAlias := step {} ord1 (.query (.v4 { subscriber := some 2 }))
    let qShort := step {} ord1 (.query (.v4 { subscriberUri := some shortUri }))
    let qOther := step {} twoAuth (.query (.v4 { subscriberUri := some otherUri }))
    ord1.holders.length = 1 ∧ (ord1.holders.head?.bind Holder.last) = some 0 ∧
    ord1.readUri dflt shortUri = .active ∧ ord1.readUri dflt canonUri = .active ∧
    ord1.read 1 = .active ∧ ord1.read 2 = .active ∧
    ord1Left.holders = [] ∧ ord1Left.read 1 = .off ∧ ord1Left.read 2 = .off ∧
    ord1Idem.holders = [] ∧ sends ord1Idem = [(.start, 0), (.stop, 1)] ∧
    ord2.holders.length = 1 ∧ (ord2.holders.head?.bind Holder.last) = some 0 ∧
    ord2Left.holders = [] ∧ sends ord2Idem = [(.start, 0), (.stop, 1)] ∧
    twoAuth.holders.length = 2 ∧
    afterLocalLeave.holders.length = 1 ∧
    afterLocalLeave.readUri dflt canonUri = .off ∧
    afterLocalLeave.readUri dflt otherUri = .pending ∧
    rebind.holders.length = 1 ∧ rebind.log.getLast? = some (.error .invalidArgument) ∧
    rebind.readUri dflt canonUri = .pending ∧ rebind.readUri dflt otherUri = .off ∧
    obs.observerUris = [canonUri] ∧
    obs.log.any (fun o => match o with | .observeUri u _ => u == canonUri | _ => false) = true ∧
    obsOff.observerUris = [] ∧
    qAlias.log.getLast? = some (.fetched [⟨dflt.topic, ⟨1, canonUri, paced⟩, .active⟩]) ∧
    qShort.log.getLast? = some (.fetched [⟨dflt.topic, ⟨1, canonUri, paced⟩, .active⟩]) ∧
    qOther.log.getLast? = some (.fetched [⟨dflt.topic, ⟨2, otherUri, {}⟩, .pending⟩]) := by decide

/-- Pending peer interest and established grant reuse across replacement (
`req~usubscription-v4-remote-last-expiry-release~1`,
`req~usubscription-v4-subscribe-remote~3`,
`req~usubscription-v4-subscribe-remote-no-duplicate-send~2`):
1. Pending first reply (`SUBSCRIBE_PENDING`) + failed replacement + final expiry sends ONE stop 2;
   duplicate tick sends no extra stop.
2. Active first reply + failed replacement + final expiry sends ONE stop 2.
3. Finite expired interest (`indefinite := false`) sends ZERO stop on both pending and active paths.
4. `100 → 10 (fail) → 100` with an active first grant restores `.active` and sends ONLY starts 0, 1.
5. `100 → 10 (fail) → 100` with a pending-only first reply does NOT treat pending as `.active`.
6. Stronger surviving demand (`holder 2` at period 10) prevents reusing period 100.
7. Outstanding stop debt forces a new start even when an earlier grant would have covered.
8. v3 controls preserve v3 behavior (no v4 auto-stop on last expiry). -/
theorem v4_peer_coverage_and_residual_interest_regression :
    let slow : Options := { expiry := some 10, period := some 100 }
    let fast : Options := { expiry := some 10, period := some 10 }
    let finPol : Policy := { indefinite := false }
    -- 1. Pending first reply + failed replacement + final expiry (+ duplicate tick).
    let pendFail := run {} [.join 1 slow, .reply 0 (Reply.ok dflt .pending),
      .join 1 fast, .reply 1 .failure, .tick 11]
    let pendFailDup := step {} pendFail (.tick 11)
    -- 2. Active first reply + failed replacement + final expiry.
    let actFail := run {} [.join 1 slow, .peer 0, .reply 0 (Reply.ok dflt .active),
      .join 1 fast, .reply 1 .failure, .tick 11]
    -- 3. Finite expired interest needs no stop (both pending and active first replies).
    let finPend := run finPol [.join 1 slow, .reply 0 (Reply.ok finPol .pending),
      .join 1 fast, .reply 1 .failure, .tick 11]
    let finAct := run finPol [.join 1 slow, .peer 0, .reply 0 (Reply.ok finPol .active),
      .join 1 fast, .reply 1 .failure, .tick 11]
    -- 4. 100 -> 10 (fail) -> 100 with active first grant sends only starts 0, 1; restores active.
    let restore100 := run {} [.join 1 slow, .peer 0, .reply 0 (Reply.ok dflt .active),
      .join 1 fast, .reply 1 .failure, .join 1 slow]
    -- 5. Pending-only first reply must NOT be treated as active on restoring 100.
    let pendOnly100 := run {} [.join 1 slow, .reply 0 (Reply.ok dflt .pending),
      .join 1 fast, .reply 1 .failure, .join 1 slow]
    -- 6. Surviving stronger demand (holder 2 at period 10) blocks period-100 reuse.
    let strongerSurv := run {} [.join 1 slow, .peer 0, .reply 0 (Reply.ok dflt .active),
      .join 2 fast, .reply 1 .failure, .join 1 slow]
    -- 7. Outstanding stop debt forces a new start.
    let debtJoin := run {} [.join 1 slow, .reply 0 (Reply.ok dflt .active),
      .leave 1, .join 1 slow]
    -- 8. v3 control: last expiry does not emit v4 auto-stop.
    let v3Ctrl := run v3 [.join 1 slow, .reply 0 (Reply.ok v3 .pending),
      .join 1 fast, .reply 1 .failure, .tick 11]
    sends pendFail = [(.start, 0), (.start, 1), (.stop, 2)] ∧
    sends pendFailDup = [(.start, 0), (.start, 1), (.stop, 2)] ∧
    sends actFail = [(.start, 0), (.start, 1), (.stop, 2)] ∧
    sends finPend = [(.start, 0), (.start, 1)] ∧
    sends finAct = [(.start, 0), (.start, 1)] ∧
    sends restore100 = [(.start, 0), (.start, 1)] ∧ restore100.read 1 = .active ∧
    pendOnly100.read 1 = .pending ∧
    sends strongerSurv = [(.start, 0), (.start, 1), (.start, 2)] ∧
    strongerSurv.read 1 = .pending ∧
    sends debtJoin = [(.start, 0), (.stop, 1), (.start, 2)] ∧
    sends v3Ctrl = [(.start, 0), (.start, 1)] := by decide

-- Concrete E06 `#guard` witnesses.
#guard sends (run {} [.join 1 { expiry := some 10, period := some 100 },
  .reply 0 (Reply.ok dflt .pending),
  .join 1 { expiry := some 10, period := some 10 },
  .reply 1 .failure, .tick 11]) = [(.start, 0), (.start, 1), (.stop, 2)]

#guard sends (run {} [.join 1 { expiry := some 10, period := some 100 },
  .peer 0, .reply 0 (Reply.ok dflt .active),
  .join 1 { expiry := some 10, period := some 10 },
  .reply 1 .failure, .join 1 { expiry := some 10, period := some 100 }]) =
  [(.start, 0), (.start, 1)]

#guard (run {} [.join 1 { expiry := some 10, period := some 100 },
  .peer 0, .reply 0 (Reply.ok dflt .active),
  .join 1 { expiry := some 10, period := some 10 },
  .reply 1 .failure, .join 1 { expiry := some 10, period := some 100 }]).read 1 = .active

#guard sends (run { indefinite := false } [.join 1 { expiry := some 10, period := some 100 },
  .reply 0 (Reply.ok { indefinite := false } .pending),
  .join 1 { expiry := some 10, period := some 10 },
  .reply 1 .failure, .tick 11]) = [(.start, 0), (.start, 1)]

private def shortLease : Options := { expiry := some 5 }

private def longLease : Options := { expiry := some 15 }

private def bounded3 : Policy := { version := .v3, indefinite := false }

private def bounded4 : Policy := { indefinite := false }

private def strengthening (p : Policy) : List Event :=
  [.join 1 shortLease, .peer 0, .reply 0 (Reply.ok p .active), .join 2 longLease]

/-- A third 5 ms client joins the live 15 ms replacement pending. Failure leaves
insufficient coverage, even though the 5 ms grant would cover the new client alone.
See req~usubscription-v3-subscribe-remote~2 and
dsn~usubscription-v3-state-machine-remote-subscribe-pending~3. -/
theorem v3_overlap :
    let xs := strengthening bounded3
    let a := run bounded3 (xs ++ [.join 3 shortLease])
    let b := run bounded3 (xs ++ [.reply 1 .failure, .join 3 shortLease])
    let c := run bounded3 (xs ++ [.join 3 {}])
    a.calls.map Call.id = [1] ∧ a.holders.map Holder.status = [.pending, .pending, .pending] ∧
    a.next = 2 ∧ b.next = 3 ∧ b.calls.map Call.options = [longLease] ∧
    b.read 2 = .pending ∧ b.read 3 = .pending ∧
    c.next = 3 ∧ c.calls.map Call.options = [{}] := by decide

#guard (run bounded3 (strengthening bounded3 ++ [.join 3 shortLease])).read 3 = .pending

#guard (run bounded3 (strengthening bounded3 ++ [.reply 1 .failure, .join 3 shortLease])).next = 3

private def relaxed (r : Reply) : State :=
  run bounded4 (strengthening bounded4 ++ [.reply 1 r, .leave 2, .join 3 shortLease])

/-- Caller-only reuse and the two distinct answered cases. Mixed status survives
fetch, sampling and unrelated removal. See
dsn~usubscription-v4-state-machine-remote-subscribe-pending~2
and req~usubscription-v4-fetch-subscriptions~3. -/
theorem v4_overlap :
    let openCall := run bounded4 (strengthening bounded4 ++ [.leave 2, .join 3 shortLease])
    let reuse := relaxed .failure
    let pending := relaxed (Reply.ok bounded4 .pending)
    let bad := relaxed .malformed
    let refused := relaxed (Reply.ok bounded4 .off)
    let rec1 : Subscriber := ⟨1, ⟨"a", 1, 1, 1, 0⟩, shortLease⟩
    let rec3 : Subscriber := ⟨3, ⟨"a", 3, 1, 1, 0⟩, shortLease⟩
    openCall.calls.map Call.id = [1] ∧ openCall.next = 2 ∧ openCall.read 3 = .pending ∧
    reuse.next = 2 ∧ reuse.read 1 = .pending ∧ reuse.read 3 = .active ∧
    reuse.readUri bounded4 rec1.uri = .pending ∧
    reuse.log.count (.publish ⟨bounded4.topic, rec1, .active⟩) = 1 ∧
    (step bounded4 reuse .fetch).log.getLast? =
      some (.fetched [⟨bounded4.topic, rec3, .active⟩, ⟨bounded4.topic, rec1, .pending⟩]) ∧
    (step bounded4 reuse .sample).log.count (.sampled 1) = 0 ∧
    (step bounded4 reuse .sample).log.count (.sampled 3) = 1 ∧
    (step bounded4 reuse (.leave 3)).read 1 = .pending ∧
    pending.next = 3 ∧ pending.read 3 = .pending ∧ bad.next = 3 ∧ bad.read 3 = .pending ∧
    refused.next = 3 ∧ refused.read 1 = .pending := by decide

#guard (relaxed .failure).holders.map Holder.status = [.active, .pending]

#guard (relaxed (Reply.ok bounded4 .pending)).calls.map Call.id = [2]

private def six : Policy := { rpcTimeout := some 360000 }

private def dispatch (id : Nat) : List Event := [.timer id, .queue id, .retry id]

/-- At equal time, acceptance before the timer can activate, acceptance after it cannot.
Stop OK remains eligible after a timer, including between queue and resend. -/
theorem timer_orders :
    let a := [Event.join 1 {}, .tick 300000]
    let b := [Event.join 1 {}, .leave 1, .tick 300000]
    let win := run six (a ++ [.reply 0 (Reply.ok six .active)] ++ dispatch 0)
    let lose := run six (a ++ [.timer 0, .reply 0 (Reply.ok six .active)])
    let retryA := run six (a ++ dispatch 0 ++ [.reply 0 (Reply.ok six .active)])
    let winB := run six (b ++ [.reply 1 .confirmed] ++ dispatch 1)
    let lateB := run six (b ++ [.timer 1, .queue 1, .reply 1 .confirmed, .retry 1])
    let retryB := run six (b ++ dispatch 1)
    let atD := step six (step six retryB (.tick 360000)) (.reply 1 .confirmed)
    let pastD := step six (step six retryB (.tick 360001)) (.reply 1 .confirmed)
    win.read 1 = .active ∧ win.next = 1 ∧ lose.read 1 = .pending ∧
    lose.calls.map Call.phase = [.timedOut] ∧
    (step six (step six lose (.queue 0)) (.retry 0)).next = 2 ∧
    retryA.next = 2 ∧ retryA.read 1 = .pending ∧ retryA.calls.map Call.due = [600000] ∧
    winB.next = 2 ∧ !winB.debt ∧ lateB.next = 2 ∧ !lateB.debt ∧
    retryB.next = 3 ∧ retryB.stopCmdOf 2 = some 0 ∧ retryB.calls.map Call.due = [600000] ∧
    atD.calls = [] ∧ !atD.debt ∧ pastD.debt ∧ pastD.calls.map Call.id = [2] := by decide

#guard (run six ([.join 1 {}, .tick 300000] ++ dispatch 0)).next = 2

#guard (run six ([.join 1 {}, .leave 1, .tick 300000] ++ dispatch 1)).next = 3

#guard (run six [.join 1 {}, .tick 299999, .timer 0]).calls.map Call.phase = [.live]

#guard (run {} [.join 1 {}, .tick 300000, .reply 0 (Reply.ok dflt .active), .timer 0]).read 1 =
  .active

#guard (run {} [.join 1 {}, .tick 300000, .timer 0, .reply 0 (Reply.ok dflt .active)]).read 1 =
  .pending

private def expireAfter (p : Policy) (r : Reply) : State :=
  run p [.join 1 shortLease, .peer 0, .reply 0 r, .tick 6, .tick 7]

/-- A malformed terminal success stops ordinary retry but cannot rule out peer interest.
An explicit refusal or a finite already-ended lease does rule it out. -/
theorem malformed_release :
    let m := expireAfter {} .malformed
    let withdrawn := step {} (step {} m (.peer 1)) (.reply 1 .confirmed)
    let omitted := expireAfter {} (.success (some 3) none)
    m.holders = [] ∧ m.peer = some {} ∧ sends m = [(.start, 0), (.stop, 1)] ∧
    m.log.contains .protocolError ∧ withdrawn.peer = none ∧ withdrawn.residual = [] ∧
    withdrawn.lastStopConfirmed ∧ sends omitted = sends m ∧
    (expireAfter bounded4 .malformed).next = 1 ∧
    (run {} [.join 1 shortLease, .reply 0 (Reply.ok dflt .off), .tick 6]).next = 1 := by decide

#guard (expireAfter {} .malformed).calls.map Call.kind = [.stop]

private def unordered : Policy := { orderedPeer := false }

private def refusedAfterStop : State :=
  run unordered [.join 1 {}, .leave 1, .peer 1, .reply 1 .confirmed, .join 2 {},
    .reply 2 (Reply.ok unordered .off), .leave 2, .peer 0]

/-- The latest confirmed stop survives an intervening refused start. Departure itself
sends nothing (req~usubscription-v4-unsubscribe-refusal-no-remote~1). The stale active
answer separately requires withdrawal, and a new logical stop replaces the identity. -/
theorem latest_stop_repair :
    let s := refusedAfterStop
    let t := step unordered s (.reply 0 (Reply.ok unordered .active))
    let afterPeer := step unordered t (.peer 3)
    s.peer = some {} ∧ s.holders = [] ∧ s.next = 3 ∧ s.lastStopConfirmed ∧
    s.latestStopCmd = some 0 ∧ t.latestStopCmd = some 1 ∧ !t.lastStopConfirmed ∧
    sends t = [(.start, 0), (.stop, 1), (.start, 2), (.stop, 3)] ∧ afterPeer.peer = none ∧
    !(step unordered t (.reset 0)).lastStopConfirmed := by decide

#guard (step unordered refusedAfterStop (.reply 0 (Reply.ok unordered .active))).next = 4

private def firstEmpty : State :=
  run unordered [.join 1 { period := some 100 }, .leave 1, .reply 0 (Reply.ok unordered .active)]

/-- Record the first answer even without holders. A duplicate cannot repair weaker
demand, but still withdraws after confirmation when nobody is tracked. -/
theorem empty_first_answer :
    let reply0 := Event.reply 0 (Reply.ok unordered .active)
    let stronger := step unordered firstEmpty (.join 2 { period := some 10 })
    let settled := step unordered firstEmpty (.reply 1 .confirmed)
    firstEmpty.answeredSuperseded = [0] ∧ firstEmpty.next = 2 ∧
    stronger.next = 3 ∧ (step unordered stronger reply0).next = 3 ∧
    (step unordered stronger reply0).calls = stronger.calls ∧
    sends (step unordered settled reply0) = [(.start, 0), (.stop, 1), (.stop, 2)] := by decide

#guard firstEmpty.answeredSuperseded = [0]

/-- Reset erases attribution, never the packet's original deadline. -/
theorem reset_rpc_deadlines :
    let p : Policy := { rpcTimeout := some 2 }
    let pre := [Event.join 1 {}, .reset 0]
    let atTwo := run p (pre ++ [.tick 2, .peer 0])
    let afterTwo := run p (pre ++ [.tick 3, .peer 0])
    let later := run six (pre ++ [.tick 310000, .peer 0, .reply 0 (Reply.ok six .active)])
    let stop := run six [.join 1 {}, .peer 0, .leave 1, .reset 0, .tick 360000, .peer 1]
    atTwo.peer = some {} ∧ afterTwo.peer = none ∧ later.peer = some {} ∧
    later.calls = [] ∧ later.supersededStarts = [] ∧ later.read 1 = .off ∧ later.next = 1 ∧
    stop.peer = none ∧ stop.stopRecords = [] ∧ stop.pendingStops = [] := by decide

#guard (run { rpcTimeout := some 2 } [.join 1 {}, .reset 0, .tick 3, .peer 0]).peer = none

#guard (run six [.join 1 {}, .reset 0, .tick 310000, .peer 0]).peer = some {}

private def blockedTTL (p : Policy) : Bool :=
  let s := run p [.join 1 {}]
  (p.activate matches .error .invalidArgument) && s.next == 0 && s.holders.isEmpty &&
    s.transit.isEmpty && s.handleBindings.isEmpty && s.log == [.error .invalidArgument]

private def timedCall (ms : Nat) : Bool :=
  let p : Policy := { rpcTimeout := some ms }
  let s := run p [.tick 20, .join 1 {}]
  match s.log.reverse with
  | .subscribed _ .pending :: .transmitted 0 r :: .sent c :: _ =>
    r.ttl == ms && c.rpcDue == 20 + ms && c.due == 300020 &&
      r.body == fields .v4 p.topic .start {}
  | _ => false

/-- Check both ends of the uint32 interval, the v3 fallback and an independent override. -/
theorem ttl_edges :
    blockedTTL { rpcTimeout := some 0 } ∧ blockedTTL { rpcTimeout := some 4294967296 } ∧
    blockedTTL { v3 with v3Timeout := 4294967296 } ∧ timedCall 1 ∧ timedCall 4294967295 ∧
    (run { v3 with v3Timeout := 4294967295 } [.join 1 {}]).calls.map Call.rpcDue =
      [4294967295] ∧
    (run { v3 with v3Timeout := 4294967296, rpcTimeout := some 1 }
      [.join 1 {}]).calls.map Call.rpcDue = [1] := by decide

#guard blockedTTL { rpcTimeout := some 0 } && blockedTTL { rpcTimeout := some 4294967296 }

#guard timedCall 1 && timedCall 4294967295

private def deniedTime (e : Event) : Bool :=
  (runChecked bounded4 [.join 1 shortLease, e]).toOption.any fun s =>
    s.log.getLast? == some (.error .invalidArgument) && s.holders.map Holder.options ==
      [shortLease] && wireSends s == [0] && s.handleBindings.length == 1

/-- Last legal second, off-grid nanoseconds, overflow, omission and past renewals use
the actual event path, including checked activation. -/
theorem timestamp_edges :
    let valid := Event.joinWire 1 none (some (253402300799, 999000000)) (some 0)
    let last : Options := { expiry := some 253402300799999, period := some 0 }
    decodeTimestamp 253402300799 999000000 = some 253402300799999 ∧
    decodeTimestamp 253402300800 0 = none ∧ decodeTimestamp 0 1000000000 = none ∧
    (run bounded4 [valid]).calls.map Call.options = [last] ∧
    (run bounded4 [.joinWire 1 none none none]).calls.map Call.options = [{}] ∧
    deniedTime (.joinWire 1 none (some (0, 500)) none) ∧
    deniedTime (.joinWire 1 none (some (253402300800, 0)) none) ∧
    deniedTime (.join 1 { expiry := some 253402300800000 }) ∧
    (run bounded4 [.tick 5, .joinWire 1 none (some (0, 5000000)) none]).next = 1 ∧
    (run bounded4 [.tick 6, .joinWire 1 none (some (0, 5000000)) none]).next = 0 := by decide

#guard deniedTime (.joinWire 1 none (some (0, 1)) none)

#guard deniedTime (.join 2 { expiry := some 253402300800000 })

#guard (relay .v4 "a" 1 1 dflt.topic .start { expiry := some 253402300800000 }).isNone

private def localKey : Uri := ⟨"a", 80, 1, 2, 0⟩

private def shortKey : Uri := { localKey with host := "" }

private def otherKey : Uri := { localKey with host := "other" }

private def seen (u : Uri) : State :=
  run {} [.watchUri otherKey, .joinUri 1 u {}, .query (.v4 {}), .reset 0]

/-- Fully qualified holder and observer sinks survive binding removal. The two roles
carry the same change payload (req~usubscription-v4-change-message-type~1). Explicit
leave retains req~usubscription-v4-unsubscribe-last-remote-change-context-subscriber~1. -/
theorem durable_keys :
    let s := seen shortKey
    let c : Change := ⟨dflt.topic, ⟨1, localKey, {}⟩, .off⟩
    let a := run {} [.joinUri 1 shortKey {}, .leaveUri localKey]
    s.log = (seen localKey).log ∧ s.log ≠ (seen otherKey).log ∧ s.handleBindings = [] ∧
    s.log.contains (.fetched [{ c with status := .pending }]) ∧
    s.log.reverse.take 4 = [.ok, .observeUri otherKey c, .notify c, .cleared] ∧
    (s.log.reverse.take 4).filterMap Output.sink? = [otherKey, localKey] ∧
    a.log.contains (.publish c) ∧ !a.log.contains (.notify c) := by decide

#guard (seen localKey).log != (seen otherKey).log

#guard (seen shortKey).log == (seen localKey).log

private def terminal : Policy := { host := "b" }

private def local3 : Policy := { terminal with version := .v3 }

/-- Numeric wraparound, wildcard service, nonconcrete authority and invalid source resource
are rejected before mutating holders, registrations or bindings. -/
theorem shorthand_checked :
    let s := run terminal [.join 1 {}, .leave 65537, .join 65535 {}, .watch 65536,
      .query (.v4 { subscriber := some 65537 })]
    s.read 1 = .active ∧ s.holders.length = 1 ∧ s.handleBindings.length = 1 ∧
    s.observerUris = [] ∧ s.log.count (.error .invalidArgument) = 4 ∧
    (run { host := "*" } [.join 1 {}]).holders = [] ∧
    (run {} [.joinUri 1 { localKey with resource := 1 } {}]).holders = [] ∧
    (run local3 [.join 1 {}, .leave 65537, .query (.v3 (.subscriber 65537))]).read 1 =
      .active ∧ (run terminal [.join 65534 {}]).read 65534 = .active := by decide

#guard (run terminal [.join 1 {}, .leave 65537]).read 1 = .active

#guard (run terminal [.join 65535 {}]).holders.isEmpty

private def alias3 : State :=
  run local3 [.joinUri 1 localKey shortLease, .joinUri 2 localKey longLease,
    .fetchSubscribers local3.topic]

/-- A v3 renewal replaces the same subscriber regardless of handle. Both aliases read,
query and remove that single identity. -/
theorem v3_aliases :
    let c : Change := ⟨local3.topic, ⟨1, localKey, longLease⟩, .active⟩
    let query := fun sel => (step local3 alias3 (.query (.v3 sel))).log.getLast?
    alias3.holders.length = 1 ∧ alias3.read 1 = .active ∧ alias3.read 2 = .active ∧
    alias3.log.getLast? = some (.fetchedSubscribers [localKey]) ∧
    query (.subscriber 2) = some (.fetched [c]) ∧
    query (.subscriberUri localKey) = some (.fetched [c]) ∧
    query (.topic local3.topic) = some (.fetched [c]) ∧
    (step local3 alias3 (.leave 2)).holders = [] ∧
    (step local3 alias3 (.leaveUri localKey)).holders = [] := by decide

#guard alias3.log.getLast? = some (.fetchedSubscribers [localKey])

private def noTopic : Policy := { dflt with topic := { dflt.topic with resource := 0 } }

private def secondTopic : Policy := { dflt with topic := { dflt.topic with resource := 32769 } }

/-- Empty registration requests share a registry across projections, even at a non-topic
resource. See req~usubscription-v4-register-notifications-request-signature~1,
req~usubscription-v4-unregister-notifications-request-signature~1,
req~usubscription-v4-register-notifications~1, req~usubscription-v4-unregister-notifications~1.
The v3 topic guard remains under dsn~usubscription-v3-register-notifications-invalid-topic~1
and dsn~usubscription-v3-unregister-notifications-invalid-topic~1. -/
theorem observer_scope :
    let d := ({} : Directory).stepV4 noTopic (.watchUri shortKey)
    let a := d.stepV4 dflt (.join 1 {})
    let b := a.stepV4 secondTopic (.join 2 {})
    let c := b.stepV4 noTopic (.unwatchUri localKey)
    let e := c.stepV4 secondTopic (.reply 0 (Reply.ok secondTopic .active))
    let noticesFor := fun (x : Directory) u =>
      ((x.project u).log.filterMap Output.sink?).count localKey
    let cleared := b.stepV4 noTopic (.reset 0)
    let legacy := { noTopic with version := .v3 }
    d.observers = [localKey] ∧ noticesFor b dflt.topic = 1 ∧ noticesFor b secondTopic.topic = 1 ∧
    c.observers = [] ∧ noticesFor e secondTopic.topic = 1 ∧
    cleared.observers = [] ∧ noticesFor cleared dflt.topic = 2 ∧
    noticesFor cleared secondTopic.topic = 2 ∧
    (runChecked noTopic [.watchUri shortKey]).toOption.map State.observerUris = some [localKey] ∧
    (run noTopic [.watch 1, .unwatch 1]).log = [] ∧
    (run legacy [.watch 1, .unwatch 1, .watchUri localKey, .unwatchUri localKey]).log =
      List.replicate 4 (.error .invalidArgument) := by decide

#guard (run noTopic [.watchUri shortKey]).observerUris = [localKey]

#guard (run noTopic [.watch 1, .unwatchUri ⟨"a", 1, 1, 1, 0⟩]).observerUris = []

private def peerKey : Uri := ⟨"other", 0, 1, 4, 0⟩

private def mixed : List Event :=
  [.join 1 { period := some 100 }, .joinUri 2 peerKey { period := some 100 },
    .joinUri 3 otherKey {}]

/-- A terminal peer has no onward RPC (dsn~usubscription-v4-state-subscribe-terminal-peer~1).
The same publisher can sample a local client every time and pace an incoming peer. Omitted
periods retain the publisher rate (req~usubscription-v4-sample-period-omitted-default~1). -/
theorem terminal_sampling :
    let samples := [Event.sample, .tick 1, .sample]
    let localRun := run terminal (mixed ++ samples)
    let relayRun := run dflt (mixed ++ [.reply 1 (Reply.ok dflt .active)] ++ samples)
    let bridged := { terminal with sameImplementation := false, peerInstance := 2 }
    let across := run bridged (mixed ++ [.reply 1 (Reply.ok bridged .active)] ++ samples)
    localRun.next = 0 ∧ localRun.read 2 = .active ∧ localRun.log.count (.sampled 1) = 2 ∧
    localRun.log.count (.sampled 2) = 1 ∧ localRun.log.count (.sampled 3) = 2 ∧
    relayRun.next = 2 ∧ relayRun.log.count (.sampled 1) = 1 ∧
    relayRun.log.count (.sampled 2) = 1 ∧ relayRun.log.count (.sampled 3) = 2 ∧
    across.next = 2 ∧ across.log.count (.sampled 1) = 1 ∧ across.log.count (.sampled 2) = 1 := by
  decide

#guard (run terminal (mixed ++ [.sample, .tick 1, .sample])).log.count (.sampled 2) = 1

private def oldEpisode (p : Policy) := run p [.join 1 {}, .leave 1, .join 2 {}]

#guard (oldEpisode v3).calls.map Call.id = [2]

#guard (oldEpisode v3).supersededStarts.map Call.id = [0]

#guard (step dflt (oldEpisode dflt) (.reply 0 (Reply.ok dflt .active))).read 2 = .pending

#guard (issue { peerInstance := 0 } {} .start {}).log = [.error .invalidArgument]

#guard (run v3 [.query (.v3 (.subscriberUri localKey))]).log = [.fetched []]

private def finitePeer : Policy := { unordered with indefinite := false }

private def longer : Options := { expiry := some 100, period := some 100 }

private def faster : Options := { expiry := some 5, period := some 10 }

private def eased : Options := { expiry := some 5, period := some 100 }

private def reordered (p : Policy) (r : Reply) :=
  run p [.join 1 longer, .join 1 faster, .join 1 eased, .peer 1,
    .reply 1 (Reply.ok p .active), .peer 0, .reply 0 r]

/-- A late matching answer cannot establish the long lease for reuse. It can still
leave actual interest after the shorter grant ends, requiring exactly one withdrawal. -/
theorem unordered_last_expiry :
    let s := reordered finitePeer (Reply.ok finitePeer .active)
    let t := step finitePeer s (.tick 6)
    let u := step finitePeer (step finitePeer t (.tick 7)) (.peer 2)
    s.read 1 = .active ∧ s.holders.map Holder.options = [eased] ∧
    s.established = some faster ∧ s.peer = some longer ∧ s.residual.contains longer ∧
    s.answeredSuperseded.contains 0 ∧ s.calls = [] ∧
    t.holders = [] ∧ t.peer = some longer ∧ t.established = none ∧
    t.pendingStops = [0] ∧ t.calls.map Call.kind = [.stop] ∧
    sends t = [(.start, 0), (.start, 1), (.stop, 2)] ∧
    wireSends u = [0, 1, 2] ∧ u.peer = none := by decide

/-- No start repair follows malformed traffic. Withdrawal at last expiry depends on
possible exposure and also works if the older request has not yet reached the peer. -/
theorem unordered_malformed_expiry :
    let s := reordered finitePeer .malformed
    let t := step finitePeer s (.tick 6)
    let queued := run finitePeer [.join 1 longer, .join 1 faster, .join 1 eased, .peer 1,
      .reply 1 (Reply.ok finitePeer .active), .tick 6]
    s.read 1 = .active ∧ s.established = some faster ∧ s.next = 2 ∧ s.calls = [] ∧
    t.holders = [] ∧ t.peer = some longer ∧ t.residual = [longer] ∧
    sends t = [(.start, 0), (.start, 1), (.stop, 2)] ∧
    queued.peer = none ∧ sends queued = sends t ∧
    (step finitePeer (step finitePeer t (.peer 2)) (.reply 2 .confirmed)).residual = [] := by
  decide

/-- Ordered replacement, the end of all finite coverage and a sole refusal need no stop. -/
theorem no_residual_controls :
    let ordered := step bounded4 (reordered bounded4 (Reply.ok bounded4 .active)) (.tick 6)
    let ended := step finitePeer (reordered finitePeer .malformed) (.tick 101)
    let refused := run unordered [.join 1 shortLease, .reply 0 (Reply.ok unordered .off), .tick 6]
    ordered.peer = none ∧ ordered.next = 2 ∧ ended.peer = none ∧ ended.next = 2 ∧
    refused.residual = [] ∧ refused.next = 1 := by decide

#guard (step finitePeer (reordered finitePeer .malformed) (.tick 6)).pendingStops == [0]

/-- A confirmed stop cannot cover an older request which executes after it. A later
grant does cover a response known to precede its send. A stale refusal is per attempt. -/
theorem lease_order_evidence :
    let p := finitePeer
    let a := run p [.join 1 longer, .leave 1, .peer 1, .reply 1 .confirmed,
      .join 1 faster, .peer 2, .reply 2 (Reply.ok p .active), .peer 0, .reply 0 .malformed,
      .tick 6]
    let b := run p [.join 1 longer, .peer 0, .reply 0 (Reply.ok p .active), .join 1 faster,
      .peer 1, .reply 1 (Reply.ok p .active), .tick 6]
    let c := run p [.join 1 longer, .join 1 faster, .reply 1 (Reply.ok p .active),
      .reply 0 (Reply.ok p .off), .tick 6]
    a.peer = some longer ∧ a.pendingStops = [1] ∧ a.settledStops = [0] ∧
    sends a = [(.start, 0), (.stop, 1), (.start, 2), (.stop, 3)] ∧
    b.next = 2 ∧ b.peer = none ∧ b.residual = [] ∧ c.next = 2 ∧ c.residual = [] := by
  decide

private def secondLocal : Policy := { terminal with topic := secondTopic.topic }

private def bothTopics := (({} : Directory).stepV4 terminal (.join 1 {})).stepV4 secondLocal
  (.join 2 {})

private def firstEntry : Change := ⟨terminal.topic, ⟨1, ⟨"b", 1, 1, 1, 0⟩, {}⟩, .active⟩

private def secondEntry : Change := ⟨secondLocal.topic, ⟨2, ⟨"b", 2, 1, 1, 0⟩, {}⟩, .active⟩

private def fetchedAt (d : Directory) (p : Policy) (f : V4Filter) :=
  ((d.stepV4 p (.query (.v4 f))).project p.topic).log.getLast?

/-- Neither the projection nor the order of admission can suppress a service result. -/
theorem directory_both_topics :
    let d := bothTopics
    let rev := (({} : Directory).stepV4 secondLocal (.join 2 {})).stepV4 terminal (.join 1 {})
    let e := d.stepV4 terminal .fetch
    let f := d.stepV4 terminal (.query (.v4 {}))
    fetchedAt d terminal {} = some (.fetched [secondEntry, firstEntry]) ∧
    fetchedAt d terminal { topic := some secondLocal.topic } = some (.fetched [secondEntry]) ∧
    fetchedAt rev secondLocal {} = some (.fetched [firstEntry, secondEntry]) ∧
    fetchedAt rev secondLocal { topic := some terminal.topic } = some (.fetched [firstEntry]) ∧
    (e.project terminal.topic).log = (d.project terminal.topic).log ++
      [.fetched [secondEntry, firstEntry]] ∧
    (f.project terminal.topic).log = (e.project terminal.topic).log ∧
    (f.project secondLocal.topic).log = (d.project secondLocal.topic).log ∧
    (f.project terminal.topic).read 1 = .active ∧ (f.project secondLocal.topic).read 2 = .active ∧
    fetchedAt {} terminal {} = some (.fetched []) := by decide

/-- The two URI patterns match in conjunction, once per canonical row. Alias lookup
uses the shared service bindings. Bad filters fail even with no stored topics. -/
theorem directory_patterns :
    let wildcard := { terminal.topic with host := "*", resource := 65535 }
    let caller := { secondEntry.holder.uri with host := "" }
    let anyCaller := { caller with host := "*", service := 65535 }
    let bad := { caller with instanceId := 0 }
    let d := bothTopics
    let aliases := d.stepV4 secondLocal (.joinUri 9 caller {})
    fetchedAt d terminal { topic := some wildcard, subscriberUri := some anyCaller } =
      some (.fetched [secondEntry, firstEntry]) ∧
    fetchedAt d terminal { topic := some wildcard, subscriberUri := some caller } =
      some (.fetched [secondEntry]) ∧
    fetchedAt d terminal { topic := some terminal.topic, subscriberUri := some caller } =
      some (.fetched []) ∧
    fetchedAt aliases terminal { subscriber := some 9 } = some (.fetched [secondEntry]) ∧
    fetchedAt d terminal { subscriber := some 65535 } = some (.error .invalidArgument) ∧
    fetchedAt {} terminal { topic := some bad } = some (.error .invalidArgument) ∧
    fetchedAt {} terminal { subscriberUri := some bad } = some (.error .invalidArgument) := by
  decide

#guard fetchedAt bothTopics terminal { subscriber := some 2 } == some (.fetched [secondEntry])

private def publisherKey : Uri := ⟨"b", 80, 1, 2, 0⟩

/-- Even a receiver elsewhere must serve a caller on the publisher's system and
transport directly. Crossing the transport domain still changes the classification. -/
theorem local_no_peer :
    let s := run dflt [.joinUri 7 publisherKey {}]
    let t := step dflt s (.leaveUri publisherKey)
    let p := { dflt with sameNetwork := false }
    dflt.remote ∧ dflt.host = "a" ∧ dflt.topic.host = publisherKey.host ∧
    dflt.canonicalCallerUri publisherKey = some publisherKey ∧ !dflt.remoteForwarding publisherKey ∧
    s.readUri dflt publisherKey = .active ∧ s.demand dflt = [] ∧ !needsStart dflt s ∧
    s.log.getLast? = some (.subscribed dflt.topic .active) ∧
    t.holders = [] ∧ sends t = [] ∧ wireSends t = [] ∧ t.transit = [] ∧
    (run p [.joinUri 7 publisherKey {}]).read 7 = .pending := by decide

/-- A local holder neither widens the relay options nor joins a pending attempt.
Peer replies, failures, optional recovery and last remote removal leave it active. While it
stays tracked that removal sends no stop
(`req~usubscription-v4-unsubscribe-no-remote-while-tracked~1`). When it later leaves as the
last tracked holder while a residual v4 peer lease remains live, it releases that lease
(matching `expiryStopDue`). -/
theorem mixed_peer_rows :
    let a := run bounded4 [.joinUri 7 publisherKey {}, .join 1 faster]
    let b := run bounded4 [.join 1 faster, .joinUri 7 publisherKey {}]
    let c := step bounded4 b (.reply 0 (Reply.ok bounded4 .off))
    let d := step bounded4 a (.leave 1)
    let e := step bounded4 (step bounded4 a (.reply 0 .failure)) (.leave 1)
    let f := step bounded4 b (.leaveUri publisherKey)
    a.read 7 = .active ∧ b.read 7 = .active ∧ a.read 1 = .pending ∧ b.read 1 = .pending ∧
    a.calls.map Call.options = [faster] ∧ b.calls.map Call.options = [faster] ∧
    c.read 7 = .active ∧ c.read 1 = .off ∧ d.read 7 = .active ∧
    sends d = [(.start, 0)] ∧ (step bounded4 d (.leave 7)).next = 2 ∧
    (step bounded4 e .recover).next = 1 ∧ f.read 1 = .pending ∧ f.next = 1 := by decide

/-- A tracked direct client blocks the call-caused v4 stop of a pending and of a confirmed
peer client, as a peer survivor does. The same departures leaving nobody behind still send
one stop. A nonmember sends none and v3 keeps its pending stop with a survivor
(`req~usubscription-v4-unsubscribe-no-remote-while-tracked~1`,
`req~usubscription-v4-unsubscribe-subscribe-pending~2`,
`req~usubscription-v4-unsubscribe-last-remote~2`,
`req~usubscription-v3-pending-cancel-stop-required-with-survivor~1`). -/
theorem direct_survivor_blocks_stop :
    let direct := Event.joinUri 7 publisherKey {}
    let grant := [Event.peer 0, .reply 0 (Reply.ok bounded4 .active)]
    let pendingMixed := run bounded4 [direct, .join 1 faster]
    let activeMixed := run bounded4 ([direct, .join 1 faster] ++ grant)
    let activeAlone := run bounded4 (.join 1 faster :: grant)
    let left := step bounded4 pendingMixed (.leave 1)
    pendingMixed.read 1 = .pending ∧ pendingMixed.read 7 = .active ∧
    !bounded4.usesPeer publisherKey ∧ pendingMixed.demand bounded4 ≠ [] ∧
    sends left = [(.start, 0)] ∧ left.next = 1 ∧ left.transit.map Call.kind = [.start] ∧
    left.read 1 = .off ∧ left.read 7 = .active ∧ left.demand bounded4 = [] ∧
    sends (run bounded4 [.join 1 faster, .leave 1]) = [(.start, 0), (.stop, 1)] ∧
    activeMixed.read 1 = .active ∧ activeAlone.read 1 = .active ∧
    sends (step bounded4 activeMixed (.leave 1)) = [(.start, 0)] ∧
    sends (step bounded4 activeAlone (.leave 1)) = [(.start, 0), (.stop, 1)] ∧
    sends (run bounded4 [.join 1 faster, .join 2 faster, .leave 1]) = [(.start, 0)] ∧
    sends (step bounded4 pendingMixed (.leave 9)) = [(.start, 0)] ∧
    sends (run bounded3 [.join 2 faster, .join 1 faster, .leave 1]) =
      [(.start, 0), (.stop, 1)] := by decide

-- An empty remainder owes the stop. A remainder of one direct client does not.
#guard sends (run bounded4 [.join 1 faster, .leave 1]) == [(.start, 0), (.stop, 1)] &&
  sends (run bounded4 [.joinUri 7 publisherKey {}, .join 1 faster, .leave 1]) == [(.start, 0)]

/-- Only the last tracked client's expiry releases remote demand: a peer client's expiry while
a direct client is still tracked sends nothing (
`req~usubscription-v4-unsubscribe-no-remote-while-tracked~1`). Once both have expired the one
stop is owed, local renewal cannot supersede it or trigger a stale stop repair, and local expiry
alone cannot release remote demand. -/
theorem mixed_peer_expiry :
    let m := run unordered [.joinUri 7 publisherKey {}, .join 1 shortLease, .tick 6]
    let a := run unordered [.joinUri 7 publisherKey shortLease, .join 1 shortLease, .tick 6]
    let b := step unordered a (.joinUri 7 publisherKey {})
    let c := step unordered b (.reply 1 .confirmed)
    let d := run unordered [.join 1 {}, .joinUri 7 publisherKey shortLease, .tick 6]
    let e := run unordered [.joinUri 7 publisherKey {}, .join 1 {}, .tick 300000,
      .timer 0, .queue 0, .retry 0]
    m.read 7 = .active ∧ m.read 1 = .off ∧ m.demand unordered = [] ∧
    sends m = [(.start, 0)] ∧
    a.read 7 = .off ∧ a.read 1 = .off ∧ a.holders = [] ∧
    sends a = [(.start, 0), (.stop, 1)] ∧ b.calls.map Call.kind = [.stop] ∧
    c.next = 2 ∧ c.lastStopConfirmed ∧ c.read 7 = .active ∧
    d.next = 1 ∧ d.read 1 = .pending ∧ d.read 7 = .off ∧
    e.next = 2 ∧ e.read 7 = .active ∧ e.read 1 = .pending := by decide

/-- Whichever kind of client expires last releases the residual peer
interest exactly once, and never while another client survives
(`req~usubscription-v4-remote-last-expiry-release~1`). The direct client outliving the peer
client sends the stop at its own expiry, so the upstream lease is not orphaned. -/
theorem mixed_peer_expiry_last_releases :
    let m := run unordered [.joinUri 7 publisherKey { expiry := some 9 }, .join 1 shortLease,
      .tick 6]
    let n := step unordered m (.tick 10)
    m.holders.map Holder.uri = [publisherKey] ∧ sends m = [(.start, 0)] ∧
    n.holders = [] ∧ sends n = [(.start, 0), (.stop, 1)] ∧
    sends (step unordered n (.tick 11)) = [(.start, 0), (.stop, 1)] := by decide

#guard (run dflt [.joinUri 7 publisherKey {}, .leave 7]).next == 0

/-- Remote v4 topic on `"b"` seen from host `"a"`. -/
private def rtMixed : Policy :=
  { version := .v4, host := "a", topic := ⟨"b", 1, 1, 1, 32768⟩,
    sameNetwork := true, sameImplementation := true }

/-- Active peer client (expires at 10) and direct client (expires at 100) sharing one lease. -/
private def rtMixedState : State :=
  { holders :=
      [⟨10, ⟨"a", 10, 1, 1, 0⟩, .active, { expiry := some 10 }, none⟩,
       ⟨20, ⟨"b", 20, 1, 1, 0⟩, .active, { expiry := some 100 }, none⟩]
    leases := [⟨1, {}, none⟩]
    established := some {}
    remoteStatus := .active }

/-- Regression: the peer client's expiry at 11 leaves the
direct client tracked and sends no stop; the direct client's expiry at 101 sends exactly one. -/
theorem cl3b_mixed_expiry_regression :
    let s1 := advance rtMixed rtMixedState 11
    let s2 := advance rtMixed s1 101
    rtMixed.usesPeer ⟨"a", 10, 1, 1, 0⟩ = true ∧ rtMixed.usesPeer ⟨"b", 20, 1, 1, 0⟩ = false ∧
    s1.holders.map Holder.uri = [⟨"b", 20, 1, 1, 0⟩] ∧
    s1.calls.any (fun c => c.kind == .stop) = false ∧
    s2.holders = [] ∧ (s2.calls.filter (fun c => c.kind == .stop)).length = 1 := by
  decide

namespace Causal

private def topic : Uri := ⟨"b",1,1,1,32768⟩

private def a : Attempt := ⟨0,0,1,topic,.start,{},10⟩

private def journal : Journal := ⟨1,1,1,none,[a],[],none,[],false,none,none,.none,0,false,false⟩

private def success (s : Journal) (id : Nat) :=
  confirmEffect s .unordered 10 id (some topic) {}

private def later := { a with id := 1, command := 1, kind := .stop }

private def retryPair := { journal with next := 3, pending := [later,{ later with id := 2 }] }

#guard (success journal 0).debt == some .stop

#guard success (success journal 0) 0 == success journal 0

#guard (success (success retryPair 2) 1).settled == [1]

#guard confirmEffect journal .unordered 10 0 none {} == journal

#guard confirmEffect journal .unordered 11 0 (some topic) {} == journal

#guard repairFor (some {}) .start { expiry := some 8 } == some .start

#guard (restoreBoot journal true false 2 1000 1).map Journal.debt == some (some .stop)

#guard restoreBoot journal false false 2 1000 1 == none

#guard backoff 8 10 2 0 1 == some 10 && backoff 8 10 3 0 1 == none

#guard (reserveRelay { version := .v3 } journal 0 2 1 .stop).isNone

#guard (reserveRelay { version := .v3 } (success journal 0) 0 2 1 .stop).isSome

#guard (restoreBoot {journal with pending := [],outbox := [a]} true false 2 0 1).map
  Journal.debt == some (some .stop)

#guard (reserveRelay { version := .v3 } journal 0 1 1 .stop).isNone

#guard !methodGate {version := .v3} 9 false none && !methodGate {version := .v3} 5 true none

#guard validTopic .v4 { topic with major := 255 } && !validTopic .v3 { topic with major := 255 }

#guard (expireCommands {retryPair with debt := some .stop, demand := some {}} 11).debt ==
  some .stop

#guard (restoreBoot {journal with demand := some {},pending := [later],next := 2}
  true false 2 10 2).map Journal.debt == some (some .stop)

private def crossedAttempts (p : Policy) (survivor : Bool) : Option (Journal × State) := do
  let st := run p (if survivor then [.join 1 {}, .join 2 {expiry := some 10}] else [.join 1 {}])
  let init : Journal := ⟨1,0,0,some {},[],[],some .start,[],true,none,none,.none,0,true,false⟩
  let started ← reserveRelay p init 0 8 8 .start
  let (owed,rest) := leaveIntent p started st 1
  let sent ← reserveRelay p owed 1 8 8 .stop
  return (sent,rest)

-- An earlier stop cannot settle the command after an unordered start.
private def crossedReplies (p : Policy) (survivor : Bool) : Bool :=
  (crossedAttempts p survivor).any fun (sent,rest) =>
    let observed := confirmEffect sent .unordered 2 0 (some p.topic) {}
    let aged := if survivor then (ageIntent p observed rest 11).1 else observed
    let done := confirmEffect aged .unordered (if survivor then 12 else 3) 1 (some p.topic) {}
    observed.demand.isSome == survivor && observed.command == 2 && observed.outbox.isEmpty &&
      done.pending.isEmpty && done.demand.isNone && done.debt == some .stop &&
      (finishShutdown done 0 0 none).isNone

#guard crossedReplies {version := .v4, orderedPeer := false} false

#guard crossedReplies {version := .v3, orderedPeer := false} false

#guard crossedReplies {version := .v3, orderedPeer := false, indefinite := false} true

-- A blocked shutdown must still admit a fresh stop and complete after its confirmation.
private def cleanupReady (p : Policy) (s : Journal) (now : Nat) : Bool :=
  s.debt == some .stop && s.demand.isNone && s.pending.isEmpty && s.outbox.isEmpty &&
    finishShutdown s 0 0 none == none && finishShutdown s 0 0 (some 5) == some (some 5) &&
    (reserveRelay p s now 8 8 .start).isNone && (reserveRelay p s now 8 8 .stop).any fun sent =>
      let done := confirmEffect sent .unordered (now+1) s.next (some p.topic) {}
      done.debt.isNone && done.pending.isEmpty && done.outbox.isEmpty &&
        done.settled.contains s.command && finishShutdown done 0 0 none == some none

-- The start expires strictly after D. The stop is still attributable at D+1.
private def reverseTimeout (p : Policy) (pruneFirst : Bool) : Bool :=
  (crossedAttempts p false).any fun (sent,_) =>
    let d := p.rpcDeadline
    let seen := confirmEffect sent .unordered 2 1 (some p.topic) {}
    let due := expireCommands seen d
    let pruned := expireCommands sent (d+1)
    let last := if pruneFirst then confirmEffect pruned .unordered (d+1) 1 (some p.topic) {}
                else expireCommands due (d+1)
    due == { seen with clock := d } && seen.pending.map Attempt.id == [0] && seen.debt == some .stop &&
      seen.command == 2 && seen.outbox.isEmpty && finishShutdown due 0 0 none == none &&
      pruned.pending.map Attempt.id == [1] && pruned.command == 2 && pruned.outbox.isEmpty &&
      pruned.debt == some .stop && last.command == (if pruneFirst then 2 else 3) &&
      last.settled == [1] && !last.settled.contains last.command && cleanupReady p last (d+2)

private def reverseBoth (p : Policy) : Bool :=
  (crossedAttempts p true).any fun (sent,rest) =>
    let seen := confirmEffect sent .unordered 2 1 (some p.topic) {}
    let replied := confirmEffect seen .unordered 3 0 (some p.topic) {}
    let (aged,st) := ageIntent p replied rest 11
    seen.command == 2 && seen.debt == some .stop && seen.pending.map Attempt.id == [0] &&
      replied.command == 3 && replied.demand == some {expiry := some 10} &&
      replied.pending.isEmpty && replied.debt == some .stop && st.holders.isEmpty &&
      aged.command == 3 && cleanupReady p aged 12

-- Indefinite upstream request for a finite local holder. Exercise both timer orders.
private def lostFinite (p : Policy) (pruneFirst : Bool) : Bool :=
  let st := run p [.join 1 {expiry := some 10}]
  let init : Journal :=
    ⟨1, 0, 0, some (aggregate p (st.demand p)), [], [], some .start, [], true, none, none, .none, 0,
     false, false⟩
  (reserveRelay p init 0 8 8 .start).any fun sent =>
    let timeout := p.rpcDeadline + 1
    let now := max 11 timeout
    let (aged,after) := if pruneFirst then ageIntent p (expireCommands sent timeout) st now
                        else ageIntent p sent st 11
    let done := if pruneFirst then aged else expireCommands aged now
    sent.pending.any (·.grant.expiry.isNone) && after.holders.isEmpty && !aged.tracked &&
      aged.demand.isNone && finishShutdown aged 0 0 none == none && cleanupReady p done (now+1)

private def unordered3 : Policy := {version := .v3, orderedPeer := false}

private def unordered4 : Policy := {version := .v4, orderedPeer := false}

#guard reverseTimeout unordered3 false

#guard reverseTimeout unordered4 false

#guard reverseTimeout unordered3 true

#guard reverseTimeout unordered4 true

#guard reverseBoth {unordered3 with indefinite := false}

#guard lostFinite unordered3 false

#guard lostFinite unordered4 false

#guard lostFinite unordered3 true

#guard lostFinite unordered4 true

#guard lostFinite {unordered3 with rpcTimeout := some 5} true

#guard lostFinite {unordered4 with rpcTimeout := some 5} true

-- A stop from the previous cycle can remain in State.calls after a fresh
-- stop settles and the journal reopens an indefinite start for the survivor.
private def reopenedRelease (rpc : Option Nat) (retryAt startAt expiry : Nat)
    (lost := false) (stopFirst := false) : Bool :=
  let p : Policy := {version := .v3, orderedPeer := false, rpcTimeout := rpc}
  let st := run p [.join 1 {}, .join 2 {expiry := some expiry}]
  let init : Journal := ⟨1,0,0,some {},[],[],some .start,[],true,none,none,.none,0,true,false⟩
  let confirm := fun s t id => confirmEffect s .unordered t id (some p.topic) {}
  let reply := fun s t id r => step p (step p s (.tick t)) (.reply id r)
  (reserveRelay p init 0 8 8 .start).any fun started =>
    let (owed,rest) := leaveIntent p started st 1
    (reserveRelay p owed 1 8 8 .stop).any fun sent =>
      let (retry,prior) := if stopFirst then
          (confirm (confirm sent 2 1) 3 0, rest)  -- reverseBoth, journal only
        else
          let active := reply rest 2 0 (Reply.ok p .active)
          let timed := step p (step p active (.tick retryAt)) (.timer 1)
          (expireCommands (confirm sent 2 0) retryAt,
           step p timed (.reply 1 (if rpc.isSome then .confirmed else .failure)))
      (reserveRelay p retry retryAt 8 8 .stop).any fun fresh =>
        let reopen := confirm fresh (retryAt+1) 2
        let stopped := if stopFirst then prior else reply prior (retryAt+1) 2 .confirmed
        (reserveRelay p reopen startAt 8 8 .start).any fun sentAgain =>
          let before := if stopFirst || lost then stopped
                        else reply stopped (startAt+1) 3 (Reply.ok p .active)
          let now := expiry + 1
          -- The lost start sent at 8 is still pending at 9, through inclusive D=10.
          let j := if lost then expireCommands (expireCommands sentAgain 9) now
                   else confirm sentAgain (startAt+1) 3
          let (final,after) := ageIntent p j before now
          reopen.debt == some .start && j.demand == some {} && j.pending.isEmpty &&
            j.debt == (if lost then some .start else none) &&
            before.calls.any (fun c => c.id == 1 && c.kind == .stop &&
              c.phase == (if rpc.isSome || stopFirst then .live else .timedOut)) &&
            residualRelease p j before after now && final.debt == some .stop &&
            (finishShutdown final 0 0 none).isNone

#guard reopenedRelease (some 5) 7 8 10

#guard reopenedRelease (some 2) 7 8 10 (lost := true)

#guard reopenedRelease none 4 6 10 (stopFirst := true)

#guard reopenedRelease none 300002 300004 300010

-- The direct holder outlives both peer demand and its RPC. It delays the
-- stop but cannot authorize dropping the residual lease without an owner.
private def lostMixed (pruneFirst : Bool) : Bool :=
  let p := {unordered4 with rpcTimeout := some (if pruneFirst then 5 else 12)}
  let st := run p [.joinUri 7 ⟨"b",7,1,1,0⟩ {expiry := some 20}, .join 1 {expiry := some 10}]
  let init : Journal := ⟨1,0,0,some {},[],[],some .start,[],true,none,none,.none,0,false,false⟩
  (reserveRelay p init 0 8 8 .start).any fun sent =>
    let pruned := if pruneFirst then expireCommands sent 6 else sent
    let (aged,rest) := ageIntent p pruned st 11
    let direct := expireCommands aged 13
    let (left,_) := leaveIntent p direct rest 7
    let (ended,_) := ageIntent p direct rest 21
    direct.pending.isEmpty && direct.debt.isNone && direct.demand.isNone && direct.tracked &&
      (reserveRelay p direct 13 8 8 .stop).isNone && finishShutdown direct 0 0 none == none &&
      finishShutdown direct 0 0 (some 7) == some (some 7) &&
      cleanupReady p left 14 && cleanupReady p ended 22 &&
      (restoreBoot direct true false 2 13 1).any (fun z => cleanupReady p z 14)

#guard lostMixed false

#guard lostMixed true

private def orderedKeepsStop (k : Kind) : Bool :=
  let s := {journal with next := 2, pending := [later,{a with kind := k}],
                         debt := some .stop, outbox := [later]}
  let t := confirmEffect s (.ordered true) 2 0 none {}
  t.pending == [later] && t.debt == some .stop && t.command == s.command && t.outbox == s.outbox

#guard orderedKeepsStop .start

#guard orderedKeepsStop .stop

private def ends : Holder := ⟨1,⟨"a",1,1,1,0⟩,.active,{expiry := some 5},none⟩

private def wants := { journal with demand := some {} }

private def mixed := run {} [.joinUri 7 ⟨"b",7,1,1,0⟩ {}, .join 1 {expiry := some 5}]

private def cancel3 := run {version := .v3} [.join 1 {}, .join 2 {}]

#guard (ageIntent {version := .v3} wants {holders := [ends],now := 5} 6).1.debt == none

#guard (ageIntent {version := .v3} wants {holders := [ends],now := 5} 5).2.holders == [ends]

#guard mixed.holders.length == 2 && (leaveIntent {} wants mixed 1).1.debt == none &&
  (leave {} mixed 1).next == mixed.next

#guard (ageIntent {} wants mixed 6).1.debt == none && (advance {} mixed 6).next == mixed.next

#guard (ageIntent rtMixed (ageIntent rtMixed wants rtMixedState 11).1
  (advance rtMixed rtMixedState 11) 101).1.debt == some .stop

#guard (leaveIntent {version := .v3} wants cancel3 1).1.debt == some .stop &&
  (leave {version := .v3} cancel3 1).next == cancel3.next + 1

#guard (stopRecords retryPair).map StopRecord.cmdId == [1,1]

#guard (expireCommands retryPair 10).pending.length == 2

#guard (expireCommands retryPair 11).debt == some .stop

#guard (expireCommands {retryPair with tracked := true} 11).debt == none

#guard (expireCommands {retryPair with tracked := true,demand := some {}} 11).debt == some .start

private def identity : Uri := ⟨"a",1,1,1,0⟩

#guard ([1,2,3,6,7,8,9] : List Nat).all fun n => methodGate {version := .v3} n true none

#guard ([1,2,3,4,5,6] : List Nat).all fun n => methodGate {version := .v4} n true none

#guard !methodGate {} 6 false none && !methodGate {} 8 true none

#guard !methodGate {} 1 true (some (0,1000000000))

#guard (handleMethod {} {} true identity 4 1 1 8 (.watchUri identity)).isSome

#guard (handleMethod {} {} true identity 6 1 1 8 (.reset 0)).isNone

#guard (handleMethod {} {} true identity 4 1 0 8 (.watchUri identity)).isNone

#guard finishShutdown retryPair 0 0 none == none

#guard finishShutdown retryPair 0 0 (some 7) == some (some 7)

#guard recoverDedup 2 1 0 (some 5) 2 [(7,5),(8,4)] == some [(7,0)]

#guard recoverDedup 2 1 0 none 2 [(7,5)] == none

private def priorCut : Snapshot := ⟨identity,3,5,identity,[topic]⟩

private def nextCut := {priorCut with revision := 6}

#guard installRevision priorCut nextCut 5 6 3 true true true true [topic,identity,topic] ==
  some (nextCut,[topic])

#guard installRevision priorCut nextCut 5 5 3 true true true true [topic] == none

#guard installRevision priorCut nextCut 5 6 3 false true true true [] == none

#guard installRevision priorCut {nextCut with topics := []} 4 6 3 true true true true [] == none

#guard installRevision priorCut {nextCut with epoch := 4} 5 6 3 true true true true [] == none

#guard installRevision priorCut nextCut 5 6 3 true true true false [topic] == none

private def v4UnordSix : Policy := { version := .v4, orderedPeer := false, rpcTimeout := some 360000 }

#guard
  let t0 := 1800000000000
  let p : Policy := { v4UnordSix with indefinite := false }
  let fin : Options := { expiry := some (t0 + 5000) }
  let s : Journal :=
    ⟨1, 1, 1, some fin, [], [], none, [], true, none, none, .finite (t0 + 5000), t0,
     false, false⟩
  restoreBoot s true true 2 (t0 - 1) 1 == none &&
    (restoreBoot s true true 2 (t0 + 2000) 1).any (fun r =>
      r.demand == some fin && r.leaseBound == .finite (t0 + 5000) && r.debt == some .start) &&
    (restoreBoot s true false 2 (t0 + 2000) 1).any (fun r =>
      r.demand.isNone && r.leaseBound == .finite (t0 + 7000) && r.debt == some .stop &&
        r.untrustedFinite && finishShutdown r 0 0 none == none) &&
    (restoreBoot s true true 2 (t0 + 5001) 1).any (fun r =>
      r.demand.isNone && r.leaseBound == .none && r.debt.isNone &&
        finishShutdown r 0 0 none == some none) &&
    (reserveRelay p { s with debt := some .start } (t0 + 5001) 8 8 .start).isNone

#guard
  let t0 := 1000000000
  let startA : Attempt := ⟨0, 0, 1, v4UnordSix.topic, .start, {}, t0 + 360000⟩
  let s : Journal :=
    ⟨1, 1, 1, none, [startA], [], some .stop, [], false, none, none, .none, t0, false, false⟩
  (restoreBoot s true true 2 (t0 + 1000) 1).any (fun r =>
    r.quiesceUntil == some (t0 + 360000) && r.leaseBound == .indefinite &&
      finishShutdown r 0 0 none == none) &&
    (restoreBoot s true true 2 (t0 + 360001) 1).any (fun r =>
      r.quiesceUntil.isNone && r.leaseBound == .indefinite && r.debt == some .stop) &&
    (restoreBoot s true false 2 (t0 + 1000) 1).any (fun r =>
      r.quiesceUntil == some (t0 + 361000) &&
        (restoreBoot (expireCommands r (t0 + 201000)) true false 3 (t0 + 201000) 1).any (fun r2 =>
          r2.quiesceUntil == some (t0 + 361000)))

-- Direct survivor blocks spurious remote stop on restart while reset and departure clean up;
-- untrusted reboot drops pre-boot finite demand without authorizing a fresh start.
#guard
  let t0 := 1800000000000
  let p : Policy := { version := .v4, orderedPeer := false }
  let establish := fun (pol : Policy) (ev : List Event) => do
    let st ← (runChecked pol (.tick t0 :: ev)).toOption
    let init : Journal :=
      ⟨1, 0, 0, none, [], [], none, [], false, none, none, .none, t0, false, false⟩
    let (need, s) := ageIntent pol init st t0
    let sent ← reserveRelay pol need t0 8 8 .start
    return (confirmEffect sent .unordered (t0 + 1) 0 (some pol.topic) (sent.demand.getD {}),
      step pol (step pol (step pol s (.peer 0)) (.tick (t0 + 1))) (.reply 0 (Reply.ok pol .active)))
  let directSafe := fun (expiry trusted : Bool) =>
    let o : Options := if expiry then { expiry := some (t0 + 5) } else {}
    (establish p [.joinUri 7 ⟨"b", 7, 1, 1, 0⟩ {}, .join 1 o]).any fun (j, s) =>
      let (pre, rest) := if expiry then ageIntent p j s (t0 + 6) else leaveIntent p j s 1
      (restoreBoot pre true trusted 2 (t0 + 7) 1).any fun r =>
        let (aged, after) := ageIntent p r (step p rest .restart) (t0 + 7)
        r.debt.isNone && r.tracked && finishShutdown r 0 0 none == none &&
          aged.debt.isNone && aged.tracked && after.read 7 == .active &&
          (reserveRelay p aged (t0 + 7) 8 8 .stop).isNone &&
          cleanupReady p (leaveIntent p aged after 7).1 (t0 + 8) &&
          (leaveIntent p aged after 7).2.established.isNone &&
          cleanupReady p (ageIntent p r (step p rest (.reset 0)) (t0 + 7)).1 (t0 + 8)
  let untrustedSafe := fun (indefinite : Bool) =>
    let pf : Policy := { p with indefinite }
    let who : Uri := ⟨"a", 2, 1, 1, 0⟩
    let expiry := if indefinite then none else some (1800000004, 0)
    (establish pf [.join 1 { expiry := some (t0 + 5000) }]).any fun (j, s) =>
      (restoreBoot j true false 2 (t0 + 2000) 1).any fun r =>
        let (aged, after) := ageIntent pf r (step pf s .restart) (t0 + 2000)
        (reserveRelay pf aged (t0 + 2000) 8 8 .stop).any fun stop =>
          let done := confirmEffect stop .unordered (t0 + 2001) 1 (some pf.topic) {}
          let ready := step pf (step pf after (.tick (t0 + 2001))) (.reply 1 .confirmed)
          let (clean, final) := ageIntent pf done ready (t0 + 2002)
          (handleMethod pf final true who 1 8 8 8 (.joinWire 2 (some who) expiry none)).any fun u =>
            let (need, st) := ageIntent pf clean u (t0 + 2002)
            (reserveRelay pf need (t0 + 2002) 8 8 .start).any fun tx =>
              tx.pending.head?.any fun a => (pendingCall pf tx a).any fun (c, _) =>
                let n := t0 + 2003
                let j' := confirmEffect tx .unordered n c.id (some pf.topic) c.options
                let wait := step pf st (.tick n)
                let dup := step pf wait (.reply 1 .confirmed)
                let got := step pf dup (.reply c.id (Reply.ok pf .active))
                aged.demand.isNone && after.holders.isEmpty && final.established.isNone &&
                  done.debt.isNone && (reserveRelay pf done (t0 + 2002) 8 8 .start).isNone &&
                  finishShutdown done 0 0 none == some none && clean.next == 2 && final.next == 2 &&
                  final.seq == 2 && u.read 2 == .pending &&
                  u.log.getLast? == some (.subscribed pf.topic .pending) &&
                  wireSends u == [0, 2] && (currentStart u).map Call.id == some 2 &&
                  (currentStart u).map Call.seq == some c.seq &&
                  (step pf u .sample).log == u.log && need.debt == some .start && c.id == 2 &&
                  c.seq == 2 && c.kind == .start && j'.debt.isNone && j'.pending.isEmpty &&
                  !dup.failed && dup.log == wait.log && (currentStart dup).map Call.id == some 2 &&
                  got.read 2 == .active && !got.failed &&
                  (step pf got .sample).log.getLast? == some (.sampled 2)
  directSafe false true && directSafe true true && directSafe false false &&
    untrustedSafe false && untrustedSafe true

-- Ordered-peer post-recovery liveness: after untrusted reboot and a journal-only recovery stop
-- (`id = 1, seq = 1`, `peerSeq = some 1`), `reconcileState` raises both `next` and `seq` to `2`
-- so a fresh subscriber emits `Call { id := 2, seq := 2 }` and `applyPeer` accepts it.
#guard
  let t0 := 1800000000000
  let p : Policy := { version := .v4, orderedPeer := true, indefinite := false }
  let init : Journal :=
    ⟨1, 0, 0, none, [], [], none, [], false, none, none, .none, t0, false, false⟩
  let ok := do
    let st ← (runChecked p [.tick t0, .join 1 { expiry := some (t0 + 5000) }]).toOption
    let (need, s0) := ageIntent p init st t0
    let sent ← reserveRelay p need t0 8 8 .start
    let j := confirmEffect sent (.ordered true) (t0 + 1) 0 (some p.topic) (sent.demand.getD {})
    let s := step p (step p (step p s0 (.peer 0)) (.tick (t0 + 1))) (.reply 0 (Reply.ok p .active))
    let r ← restoreBoot j true false 2 (t0 + 2000) 1
    let (aged, after) := ageIntent p r (step p s .restart) (t0 + 2000)
    let stop ← reserveRelay p aged (t0 + 2000) 8 8 .stop
    let a1 ← stop.pending.head?
    let (cStop, _) ← pendingCall p stop a1
    let onWire := { after with transit := cStop :: after.transit }
    let afterPeerStop := step p (step p onWire (.tick (t0 + 2001))) (.peer cStop.id)
    let done := confirmEffect stop (.ordered true) (t0 + 2001) 1 (some p.topic) {}
    let ready := step p afterPeerStop (.reply 1 .confirmed)
    let (clean, final) := ageIntent p done ready (t0 + 2002)
    let u := step p final (.join 2 { expiry := some (t0 + 4000) })
    let delivered := step p u (.peer 2)
    return s.peerSeq == some 0 && cStop.id == 1 && cStop.seq == 1 && cStop.kind == .stop &&
      afterPeerStop.peer.isNone && afterPeerStop.peerSeq == some 1 &&
      clean.next == 2 && final.next == 2 && final.seq == 2 &&
      (currentStart u).map Call.id == some 2 && (currentStart u).map Call.seq == some 2 &&
      delivered.transit.isEmpty && delivered.peer.isSome && delivered.peerSeq == some 2
  ok == some true

-- Concrete regression guards for direct-holder stops, reboot clock floor, reconciliation,
-- `joinMethod` `.leaveUri` stop debt (v3/v4 live/post-reboot), and end-to-end `effects` budget:
#guard
  let t0 := 1800000000000
  let init : Journal := ⟨1, 0, 0, none, [], [], none, [], false, none, none, .none, t0, false, false⟩
  let pOrd : Policy := { version := .v4, orderedPeer := true, indefinite := false }
  let pUnord : Policy := { version := .v4, orderedPeer := false, indefinite := true }
  let pV3 : Policy := { version := .v3, orderedPeer := true, indefinite := false }
  let direct7 : Uri := ⟨"b", 7, 1, 1, 0⟩
  let u1 : Uri := ⟨"a", 1, 1, 1, 0⟩
  let u2 : Uri := ⟨"a", 2, 1, 1, 0⟩
  -- Direct survivor blocks no-client withdrawal in handleSupersededStart even with lastStopConfirmed.
  let s1 := run pUnord [.join 1 {}, .leave 1, .reply 1 .confirmed, .joinUri 7 direct7 {},
    .reply 0 (Reply.ok pUnord .active)]
  -- Direct survivor leaving last releases live confirmed peer lease.
  let s2 := run pOrd [.tick t0, .joinUri 7 direct7 {}, .join 1 {}, .peer 0,
    .reply 0 (Reply.ok pOrd .active), .leave 1, .leave 7]
  -- leaveIntent after trusted reboot at t0+5001 ages expired peer holder instead of resurrecting.
  let sub3Ok :=
    let st1 := run pOrd [.tick t0, .joinUri 7 direct7 {}, .join 1 { expiry := some (t0 + 5000) }]
    let (j1, st2) := ageIntent pOrd init st1 t0
    (reserveRelay pOrd j1 t0 6 6 .start).any fun j2 =>
      let st3 := step pOrd (step pOrd st2 (.peer 0)) (.reply 0 (Reply.ok pOrd .active))
      let j3 := confirmEffect j2 (.ordered true) t0 0 (some pOrd.topic) { expiry := some (t0 + 5000) }
      (restoreBoot j3 true true 2 (t0 + 5001) 1).any fun jBoot =>
        let (jAfter, stAfter) := leaveIntent pOrd jBoot (step pOrd st3 .restart) 7
        jAfter.demand.isNone && jAfter.debt != some .start && stAfter.holders.isEmpty
  -- joinMethod reconciles untrusted reboot before admitting new finite subscriber.
  let sub4Ok :=
    let st1 := run pOrd [.tick t0, .join 1 { expiry := some (t0 + 5000) }]
    let (j1, st2) := ageIntent pOrd init st1 t0
    (reserveRelay pOrd j1 t0 6 6 .start).any fun j2 =>
      (restoreBoot j2 true false 2 (t0 + 2000) 1).any fun jBoot =>
        let ev := Event.joinWire 2 (some u2) (some (1800000006, 0)) none
        (joinMethod pOrd jBoot (step pOrd st2 .restart) (t0 + 2000) true u2 1 8 8 8 ev).any
          fun (jAfter, stAfter) =>
            !jAfter.untrustedFinite && stAfter.read 2 == .pending &&
              (ageIntent pOrd jAfter stAfter (t0 + 2000)).2.read 2 == .pending
  -- A1: v4 live & post-reboot (.indefinite lease) unsubscribe while .start is pending.
  let v4LeaveOk :=
    let (j1, st1) := ageIntent pOrd init (run pOrd [.tick t0, .joinUri 1 u1 {}]) t0
    (reserveRelay pOrd j1 t0 6 6 .start).any fun j2 =>
      (joinMethod pOrd j2 st1 t0 true u1 2 8 8 8 (.leaveUri u1)).any (fun (jo, so) =>
        so.holders.isEmpty && so.calls.map Call.kind == [.stop] &&
          jo.debt == some .stop && (reserveRelay pOrd jo t0 6 6 .stop).isSome) &&
      (restoreBoot j2 true false 2 (t0 + 2000) 1).any fun jb =>
        let (ja, sa) := ageIntent pOrd jb (step pOrd st1 .restart) (t0 + 2000)
        (reserveRelay pOrd ja (t0 + 2000) 6 6 .start).any fun jp =>
          jp.leaseBound == .indefinite &&
            (joinMethod pOrd jp sa (t0 + 2000) true u1 2 8 8 8 (.leaveUri u1)).any fun (jo, so) =>
              so.holders.isEmpty && jo.debt == some .stop &&
                (reserveRelay pOrd jo (t0 + 2000) 6 6 .stop).isSome
  -- A1: v3 pending-cancel with surviving holder preserves stop debt.
  let v3LeaveOk :=
    let (j1, st1) := ageIntent pV3 init (run pV3 [.tick t0, .joinUri 1 u1 {}, .joinUri 2 u2 {}]) t0
    (reserveRelay pV3 j1 t0 6 6 .start).any fun j2 =>
      (joinMethod pV3 j2 st1 t0 true u2 2 8 8 8 (.leaveUri u2)).any fun (jo, so) =>
        so.holders.length == 1 && so.calls.map Call.kind == [.stop] &&
          jo.demand == some {} && jo.debt == some .stop && (reserveRelay pV3 jo t0 6 6 .stop).isSome
  -- A2: aging expiry (4 effects) + join (5 effects) = 9 total rejected at effects=5 and 8, ok at 9.
  let budgetOk :=
    let p4i : Policy := { pOrd with indefinite := true }
    let (j1, st1) := ageIntent p4i init
      (run p4i [.tick t0, .joinUri 1 u1 { expiry := some (t0 + 5000) }]) t0
    (reserveRelay p4i j1 t0 6 6 .start).any fun j2 =>
      let st2 := step p4i (step p4i st1 (.peer 0)) (.reply 0 (Reply.ok p4i .active))
      let j3 := confirmEffect j2 (.ordered true) t0 0 (some p4i.topic) {}
      let ev := Event.joinWire 2 (some u2) none none
      (joinMethod p4i j3 st2 (t0 + 5001) true u2 1 8 8 5 ev).isNone &&
        (joinMethod p4i j3 st2 (t0 + 5001) true u2 1 8 8 8 ev).isNone &&
        (joinMethod p4i j3 st2 (t0 + 5001) true u2 1 8 8 9 ev).any fun (_, so) =>
          so.log.length == st2.log.length + 9
  s1.lastStopConfirmed && s1.read 7 == .active && s1.next == 2 && !s1.calls.any (·.kind == .stop) &&
    s2.holders.isEmpty && s2.calls.map Call.kind == [.stop] &&
    sub3Ok && sub4Ok && v4LeaveOk && v3LeaveOk && budgetOk

end Causal

end Subscription

end Execution

end UPProtocol
