import UPProtocol.Spec.Profile.Wires.Serialized
import UPProtocol.Thm.Profile.Wires.Rpc
import UPProtocol.Thm.Wires.Serialized

/-!
# Profile bounded serialized receive and arbitrated reply proofs

Proves:
* `req~ssr-e2e-max-length-stated~3` (mapping finite inner largest encoding `M` to `M + H` and
  unbounded inner wires to `none`, rejecting frames exceeding `P_max` or route bound `B` before
  replay commit while admitting evolved writers up to `min(2^32 - 1, P_max, B)`),
* `req~ssr-e2e-serialized-maximum-setup-refused~1` (isolated setup-refusal guards for arithmetic
  overflow, four-octet `Length` capacity `2^32 - 1`, and composition `P_max`),
* `req~ssr-e2e-client-refusal-named~3` (Stage 1–4b client response refusal precedence),
* Numeric `u32` bounds on saturating per-sender profile counters distinct from preserved 48/80-bit
  join coordinates (`LRC-64`), and
* Arbitrated serialized reply reception with separately judged clocks.

## Main theorems

* `profile_declared_max_length`, `receive_value_bounded_rejects_oversize`,
  `receive_value_bounded_rejects_over_route_bound`,
  `receive_reply_arbitrated_membership_closes_at_due`,
  `receive_reply_arbitrated_aged_pending`, `receive_reply_arbitrated_clock_no_charge`,
  `client_echo_precedes_status_mismatch`, `rust_account_counters_bounded`,
  `rust_reading_exact_lt_u32`, `rust_join_preserves_full_stamp`.
-/

namespace UPProtocol.Profile.Wires.Serialized

open UPProtocol.Wires
open UPProtocol.Wires.E2E
open UPProtocol.Wires.Replay
open UPProtocol.Wires.Serialized
open UPProtocol.Profile.Wires.Rpc

/-- A serialized frame exceeding `d.maxExtent` is rejected as `.encoding` before replay
state is updated. -/
theorem receive_value_bounded_rejects_oversize {α : Type} (d : Composition α)
    (t : Table) (a : Arrival) (outer : Nat) (present available : Bool)
    (hMem : member t.plan a.sender = true) (hTime : a.onTime = true)
    (hPres : present = true) (hOuter : outer = d.outer)
    (hSetup : setup d = true) (hKind : d.kind = incoming t.plan.key)
    (hOver : a.payload.length > d.maxExtent) :
    let del := receiveValueBounded d t a outer present available
    del.receipt = ⟨t, .encoding⟩ ∧ del.readback = none := by
  have hOverCeil : d.outerCeiling < a.payload.length := by
    unfold Composition.outerCeiling; omega
  simp [receiveValueBounded, receiveValue, ingress, UPProtocol.Wires.Rpc.screen,
    hMem, hTime, hPres, hOuter, hSetup, hKind, hOverCeil, receiptOf]

/-- A serialized frame exceeding the route's configured payload bound `B` (`d.routeBound`) is
rejected as `.encoding` before replay state is updated (`req~ssr-e2e-max-length-stated~3`). -/
theorem receive_value_bounded_rejects_over_route_bound {α : Type} (d : Composition α)
    (t : Table) (a : Arrival) (outer : Nat) (present available : Bool)
    (hMem : member t.plan a.sender = true) (hTime : a.onTime = true)
    (hPres : present = true) (hOuter : outer = d.outer)
    (hSetup : setup d = true) (hKind : d.kind = incoming t.plan.key)
    (hOver : a.payload.length > d.routeBound) :
    let del := receiveValueBounded d t a outer present available
    del.receipt = ⟨t, .encoding⟩ ∧ del.readback = none := by
  have hOverCeil : d.outerCeiling < a.payload.length := by
    unfold Composition.outerCeiling; omega
  simp [receiveValueBounded, receiveValue, ingress, UPProtocol.Wires.Rpc.screen,
    hMem, hTime, hPres, hOuter, hSetup, hKind, hOverCeil, receiptOf]

/-- Profile E2E declared maximum encoded length maps a finite inner largest encoding `M` to
`M + H` (`H = 32` on topic, `H = 48` on RPC) and an unbounded inner wire (`none`) to `none`
(`req~ssr-e2e-max-length-stated~3`). -/
theorem profile_declared_max_length {α : Type} (d : Composition α) :
    profileDeclaredMaxLength d = d.inner.maximum.map (fun m => headerSize d.kind + m) := rfl

/-- On a tied serialized reply with membership failure strictly after `D`, membership
short-circuits the frame checks AND arbitration closes the due call. -/
theorem receive_reply_arbitrated_membership_closes_at_due {α : Type}
    (c : UPProtocol.Wires.Rpc.Client) (tie : UPProtocol.Wires.Rpc.Tenure)
    (d : Composition α) (pkt : UPProtocol.Wires.Rpc.Packet) (k : UPProtocol.Wires.Rpc.Clocks)
    (now : Nat) (avail : Bool) (token : UPProtocol.Wires.Rpc.Claim c)
    (hCorr : UPProtocol.Wires.Rpc.correlate c tie = some token)
    (hMiss : member c.plan pkt.sender = false) (hWall : k.wall = some now)
    (hDue : c.deadline < now) :
    let resp := receiveReplyArbitrated c tie d pkt k avail
    resp.gates = [.membership] ∧
    resp.charge = some (UPProtocol.Wires.Rpc.debit c.plan.key .membership) ∧
    resp.update.call.openCall = false ∧
    resp.update.timeout = some (UPProtocol.Wires.Rpc.timeoutName
      (UPProtocol.Wires.Rpc.refuse token .membership)) := by
  have h := arbitrate_membership_after_deadline_closes (α := α) token now hDue
  simp only at h
  simp [receiveReplyArbitrated, hCorr, UPProtocol.Wires.Rpc.screen, hMiss,
    UPProtocol.Wires.Rpc.Screen.trace, hWall, UPProtocol.Wires.Rpc.Failure.chargesFrame, h]

/-- An aged response (or any frame-only time refusal) on the arbitrated path is
refused under its own name and leaves the call pending for a later reply. -/
theorem receive_reply_arbitrated_aged_pending {α : Type}
    (c : UPProtocol.Wires.Rpc.Client) (tie : UPProtocol.Wires.Rpc.Tenure)
    (d : Composition α) (pkt : UPProtocol.Wires.Rpc.Packet) (k : UPProtocol.Wires.Rpc.Clocks)
    (now : Nat) (avail : Bool) (token : UPProtocol.Wires.Rpc.Claim c)
    (hCorr : UPProtocol.Wires.Rpc.correlate c tie = some token)
    (hMem : member c.plan pkt.sender = true)
    (hAged : UPProtocol.Wires.Rpc.timeVerdict c.deadline k = .responseAged)
    (hWall : k.wall = some now) (hTimely : now ≤ c.deadline) :
    let resp := receiveReplyArbitrated c tie d pkt k avail
    resp.update.call.openCall = true ∧ resp.update.call.last = some .responseAge ∧
      resp.update.timeout = none := by
  simp [receiveReplyArbitrated, hCorr, UPProtocol.Wires.Rpc.screen, hMem, hAged, hWall,
    UPProtocol.Wires.Rpc.Verdict.failure, arbitrateStep, UPProtocol.Wires.Rpc.step,
    UPProtocol.Wires.Rpc.refuse, UPProtocol.Wires.Rpc.claimed, token.pending,
    Nat.not_lt.mpr hTimely]

/-- A failed call-clock read ends the call but posts no frame debit. -/
theorem receive_reply_arbitrated_clock_no_charge {α : Type}
    (c : UPProtocol.Wires.Rpc.Client) (tie : UPProtocol.Wires.Rpc.Tenure)
    (d : Composition α) (pkt : UPProtocol.Wires.Rpc.Packet) (k : UPProtocol.Wires.Rpc.Clocks)
    (avail : Bool) (token : UPProtocol.Wires.Rpc.Claim c)
    (hCorr : UPProtocol.Wires.Rpc.correlate c tie = some token)
    (hMem : member c.plan pkt.sender = true) (hWall : k.wall = none) :
    let resp := receiveReplyArbitrated c tie d pkt k avail
    resp.charge = none ∧ resp.update.call.openCall = false := by
  have v : UPProtocol.Wires.Rpc.timeVerdict c.deadline k = .clockFailed := by
    simp [UPProtocol.Wires.Rpc.timeVerdict, hWall]
  simp [receiveReplyArbitrated, hCorr, UPProtocol.Wires.Rpc.screen, hMem, v, hWall,
    UPProtocol.Wires.Rpc.Verdict.failure, UPProtocol.Wires.Rpc.Failure.chargesFrame,
    arbitrateStep, UPProtocol.Wires.Rpc.step]

/-- Stage 4a echo failures (`misaddressed`, `stale`, `wrongCall`) strictly precede Stage 4b
`outerStatus` (`req~ssr-e2e-client-refusal-named~3`). -/
theorem client_echo_precedes_status_mismatch (call : Call) (bs : Bytes)
    (hEcho : field bs 24 4 ≠ call.clientID ∨
      (stamp bs).incarnation ≠ call.sent.incarnation ∨
      (stamp bs).counter ≠ call.sent.counter) :
    UPProtocol.Wires.Rpc.checkEcho call bs ≠ some .outerStatus ∧
    (UPProtocol.Wires.Rpc.checkEcho call bs).isSome = true := by
  unfold UPProtocol.Wires.Rpc.checkEcho
  by_cases h1 : field bs 24 4 ≠ call.clientID
  · simp [h1]
  · by_cases h2 : (stamp bs).incarnation ≠ call.sent.incarnation
    · simp [h1, h2]
    · have h3 : (stamp bs).counter ≠ call.sent.counter := by
        rcases hEcho with a | b | c
        · exact absurd a h1
        · exact absurd b h2
        · exact c
      simp [h1, h2, h3]

/-- Every updated saturating per-sender counter of a profile slot under `rustCeiling` is bounded
numerically by `2^32 - 1` (`LRC-64`, `03:W17`). -/
theorem rust_account_counters_bounded (x : Slot) (s : Stamp) (j : Result)
    (hCeil : x.figures.ceiling = rustCeiling)
    (hRef : ∀ c, x.figures.refused c ≤ 2^32 - 1) :
    let figs := (account x s j).figures
    figs.lost ≤ 2^32 - 1 ∧
    figs.late ≤ 2^32 - 1 ∧
    figs.gaps ≤ 2^32 - 1 ∧
    figs.restarts ≤ 2^32 - 1 ∧
    figs.resyncs ≤ 2^32 - 1 ∧
    (∀ c, figs.refused c ≤ 2^32 - 1) := by
  have hObsCeil : (observe x s j).ceiling = rustCeiling := by
    unfold observe charge
    cases j.event <;> simp [hCeil]
  have hObsRef : ∀ c, (observe x s j).refused c ≤ 2^32 - 1 := by
    intro c
    have hCh : (charge x.figures j.refusal).refused c ≤ 2^32 - 1 := by
      unfold charge
      dsimp only
      split
      · simp only [hCeil, rustCeiling, satAt]; exact Nat.min_le_right _ _
      · exact hRef c
    unfold observe
    cases j.event <;> simpa using hCh
  refine ⟨?_, ?_, ?_, ?_, ?_, hObsRef⟩
  · simp only [account, hObsCeil, rustCeiling, satAt]; exact Nat.min_le_right _ _
  · simp only [account, hObsCeil, rustCeiling, satAt]; exact Nat.min_le_right _ _
  · simp only [account, hObsCeil, rustCeiling, satAt]; exact Nat.min_le_right _ _
  · simp only [account, hObsCeil, rustCeiling, satAt]; exact Nat.min_le_right _ _
  · simp only [account, hObsCeil, rustCeiling, satAt]; exact Nat.min_le_right _ _

/-- Under `rustCeiling`, any adoption figure reported as `.exact m` is strictly below `2^32 - 1`
(values at or above `2^32 - 1` carry the `.saturated` label, distinct from `.unknown`). -/
theorem rust_reading_exact_lt_u32 (n m : Nat) (h : readingAt rustCeiling n = .exact m) :
    m < 2^32 - 1 := by
  simp only [readingAt, rustCeiling] at h
  split at h
  · cases h; assumption
  · contradiction

/-- Unlike saturating `u32` counters, join coordinates retain the full 48-bit counter and 80-bit
incarnation without narrowing or saturation (`LRC-64`, `03:W17`). -/
theorem rust_join_preserves_full_stamp (x : Slot) (s : Stamp) (j : Result)
    (hJoin : j.event = .join) :
    (account x s j).figures.join = some s := by
  simp [account, observe, hJoin]

-- Concrete Stage 5 `#guard` checks for `req~ssr-e2e-max-length-stated~3` (WR9),
-- `req~ssr-e2e-serialized-maximum-setup-refused~1` (WR9A), `req~ssr-e2e-client-refusal-named~3`,
-- and `LRC-64` (48/80-bit join stamp preserved alongside u32 loss saturation).
private def pRawFmt : Format := ⟨.raw, 0xf002, 1, false, false⟩
private def pRawDep : UPProtocol.Wires.Rpc.Deployment :=
  ⟨none, [(0xf006, ⟨0xf002, 2, 1, none, none⟩)]⟩
private def pPolicy (pmax : Nat) : DeploymentPolicy := ⟨pRawDep, [(0xf006, pmax)], []⟩
private def pBounded (k : Kind) (m pmax b : Nat) : Composition Bytes :=
  ⟨{ bytesContract pRawFmt with maximum := some m }, pRawDep, 0xf006, k, pmax, b, none, none,
    pPolicy pmax⟩
private def pUnbounded (k : Kind) (pmax b : Nat) (pol : DeploymentPolicy := pPolicy pmax) :
    Composition Bytes :=
  ⟨bytesContract pRawFmt, pRawDep, 0xf006, k, pmax, b, none, none, pol⟩
-- WR9: finite inner M maps to M + 32 (topic) / M + 48 (RPC); unbounded maps to none.
#guard profileDeclaredMaxLength (pBounded .topic 16 100 100) == some 48
#guard profileDeclaredMaxLength (pBounded .request 16 100 100) == some 64
#guard profileDeclaredMaxLength (pUnbounded .topic 100 60) == none
private def pErrOf {ε α : Type} : Except ε α → Option ε
  | .error e => some e
  | .ok _ => none
-- WR9A: isolated arithmetic overflow, 2^32 - 1 Length overflow, P_max, equality, and B < P_max.
#guard pErrOf (profileSetupCheck (pBounded .topic 65504 200000 200000) (some 65535)) ==
  some .extentArithmeticOverflow
#guard pErrOf
    (profileSetupCheck (pBounded .request (2^32 - 48) (2^32 - 1) (2^32 - 1)) (some (2^64 - 1))) ==
  some .lengthFieldOverflow
#guard pErrOf (profileSetupCheck (pBounded .topic 69 100 200) none) == some .exceedsCompositionMax
#guard (profileSetupCheck (pBounded .topic 68 100 200) none).isOk
#guard (profileSetupCheck (pBounded .topic 68 100 60) none).isOk
-- ODD-B-B11: profile setup requires the policy-registered `(outer, P_max)`: with one policy fixing
-- `P_max = 100` for `0xF006`, `48` is refused, `100` passes, and the local `B` stays free.
#guard pErrOf (profileSetupCheck (pUnbounded .topic 48 100 (pPolicy 100)) none) ==
  some .ceilingPolicyMismatch
#guard (profileSetupCheck (pUnbounded .topic 100 100 (pPolicy 100)) none).isOk
#guard (profileSetupCheck (pUnbounded .topic 100 60 (pPolicy 100)) none).isOk
#guard pErrOf (profileSetupCheck (pUnbounded .topic 100 100 ⟨pRawDep, [], []⟩) none) ==
  some .ceilingPolicyMismatch
-- WR9: evolved XCDR2 peer writer (extent 48) strictly between M_local + H = 44 and B = 56 fits
-- `outerCeiling` (56), whereas a 57-byte frame exceeds `B` and stops at `.encoding`.
private def pEvolEp : XCDR2.Endpoint :=
  { reader := [⟨"a", .u8, [], true, none⟩]
    alternatives := [[⟨"a", .u8, [], true, none⟩, ⟨"b", .u32, [], false, none⟩]]
    maxSize := 64 }
private def pEvolDep : UPProtocol.Wires.Rpc.Deployment :=
  ⟨none, [(0xf007, ⟨0xf004, 3, 2, none, none⟩)]⟩
private def pEvolComp : Composition XCDR2.Value :=
  ⟨xcdrContract pEvolEp 0xf004 false false, pEvolDep, 0xf007, .topic, 64, 56, none, none,
    ⟨pEvolDep, [(0xf007, 64)], []⟩⟩
#guard (profileSetupCheck pEvolComp none).isOk
#guard profileDeclaredMaxLength pEvolComp == some 44
#guard pEvolComp.outerCeiling == 56 && pEvolComp.admittedInputMax == 48
-- `req~ssr-e2e-client-refusal-named~3`: echo mismatch strictly precedes outer status mismatch.
private def pEchoCall : Call := ⟨0x7bf89893, ⟨42, 99⟩, 0⟩
private def pBadEchoAndStatus : Bytes :=
  writeBE 4 0xd3bf92a1 ++ writeBE 4 48 ++ writeBE 6 43 ++ writeBE 10 99 ++
  writeBE 4 0x7bf89893 ++ [3, 1] ++ writeBE 2 5 ++ [0] ++ List.replicate 15 0
#guard UPProtocol.Wires.Rpc.checkEcho pEchoCall pBadEchoAndStatus == some .wrongCall
-- LRC-64: join keeps 48-bit counter (2^48 - 1) & 80-bit incarnation (2^80 - 1),
-- while `lost` saturates at u32.
private def pWideStamp : Stamp := ⟨2^48 - 1, 2^80 - 1⟩
private def pJoinRes : Result := ⟨.init, none, .join, 2^40, false⟩
#guard (account rustSlot pWideStamp pJoinRes).figures.join == some pWideStamp
#guard (account rustSlot pWideStamp pJoinRes).figures.lost == 2^32 - 1
-- ODD-C-09: the profile slot's cumulative figure follows the sealed sequence at `rustCeiling`.
#guard ([.exact 5, .unknown, .exact 2].foldl (Cumulative.add rustCeiling) {value := 2^32 - 3}) ==
  ({value := 2^32 - 1, saturated := true, incomplete := true} : Cumulative)

end UPProtocol.Profile.Wires.Serialized
