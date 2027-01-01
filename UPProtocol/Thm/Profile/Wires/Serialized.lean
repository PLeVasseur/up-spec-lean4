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
  join coordinates, and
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

/-- The returned state can be fed back to either checked receiver, including on rejection. -/
theorem serialized_history {α : Type} (d : Composition α) (t : RustTable) (a : Arrival)
    (outer : Nat) (present available : Bool) :
    TableHistory (receiveValueBounded d t a outer present available).receipt.table := by
  simp only [receiveValueBounded, receiveValue, ingress, UPProtocol.Wires.Rpc.screen]
  repeat' first | exact t.checked | exact TableHistory.step _ _ t.checked | split |
    (simp only [receiptOf, receive]; split)

/-- A serialized frame exceeding `d.maxExtent` is rejected as `.encoding` before replay
state is updated. -/
theorem receive_value_bounded_rejects_oversize {α : Type} (d : Composition α)
    (t : RustTable) (a : Arrival) (outer : Nat) (present available : Bool)
    (hMem : member t.table.plan a.sender = true) (hTime : a.onTime = true)
    (hPres : present = true) (hOuter : outer = d.outer)
    (hSetup : setup d = true) (hKind : d.kind = incoming t.table.plan.key)
    (hOver : a.payload.length > d.maxExtent) :
    let del := receiveValueBounded d t a outer present available
    del.receipt = ⟨t.table, .encoding⟩ ∧ del.readback = none := by
  have hOverCeil : d.outerCeiling < a.payload.length := by
    unfold Composition.outerCeiling; omega
  simp [receiveValueBounded, receiveValue, ingress, UPProtocol.Wires.Rpc.screen,
    hMem, hTime, hPres, hOuter, hSetup, hKind, hOverCeil, receiptOf]

/-- A serialized frame exceeding the route's configured payload bound `B` (`d.routeBound`) is
rejected as `.encoding` before replay state is updated (`req~ssr-e2e-max-length-stated~3`). -/
theorem receive_value_bounded_rejects_over_route_bound {α : Type} (d : Composition α)
    (t : RustTable) (a : Arrival) (outer : Nat) (present available : Bool)
    (hMem : member t.table.plan a.sender = true) (hTime : a.onTime = true)
    (hPres : present = true) (hOuter : outer = d.outer)
    (hSetup : setup d = true) (hKind : d.kind = incoming t.table.plan.key)
    (hOver : a.payload.length > d.routeBound) :
    let del := receiveValueBounded d t a outer present available
    del.receipt = ⟨t.table, .encoding⟩ ∧ del.readback = none := by
  have hOverCeil : d.outerCeiling < a.payload.length := by
    unfold Composition.outerCeiling; omega
  simp [receiveValueBounded, receiveValue, ingress, UPProtocol.Wires.Rpc.screen,
    hMem, hTime, hPres, hOuter, hSetup, hKind, hOverCeil, receiptOf]

/-- Profile E2E declared maximum encoded length maps a finite inner largest encoding `M` to
`M + H` (`H = 32` on topic, `H = 48` on RPC) and an unbounded inner wire (`none`) to `none`
(`req~ssr-e2e-max-length-stated~3`). -/
theorem profile_declared_max_length {α : Type} (d : Composition α) :
    profileDeclaredMaxLength d = d.inner.maximum.map (fun m => headerSize d.kind + m) := rfl

/-- On a due call (strictly after `D`, or with a failed wall read) the call expires first and the
arriving frame is the one execution debit `late`. No gate is entered, so membership is never
consulted, no frame debit is posted and nothing is read from the packet; the expiry names the
cause the call already had (`req~ssr-rpc-ttl-end-names-last-refusal~3`,
`req~ssr-clock-failure-no-frame-refusal~1`). -/
theorem receive_reply_arbitrated_due_expires_first {α : Type}
    (c : UPProtocol.Wires.Rpc.Client) (tie : ResponseTie)
    (d : Composition α) (pkt : UPProtocol.Wires.Rpc.Packet) (k : UPProtocol.Wires.Rpc.Clocks)
    (avail : Bool) (due : callDue c k.wall = true) :
    let resp := receiveReplyArbitrated c tie d pkt k avail
    resp.tieDebit = some .late ∧ resp.gates = [] ∧ resp.charge = none ∧ resp.result = none ∧
    resp.update.call.openCall = false ∧ resp.update.call.last = c.last ∧
    resp.update.call.advisory = c.advisory ∧
    resp.update.timeout = some (UPProtocol.Wires.Rpc.timeoutName c) := by
  have h := arbitrate_due_expires_first (α := Unit) c k.wall .timer due
  simp only [arbitrateStep, due, ↓reduceIte] at h
  simp only [receiveReplyArbitrated, due, ↓reduceIte]
  exact ⟨trivial, trivial, trivial, trivial, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- A nonmember frame that arrives strictly after `D` posts no membership debit and cannot
rename the expiry: the due call closes with the cause it had at `D`, even though the frame
would have tied to the still-open tenure. -/
theorem receive_reply_arbitrated_membership_closes_at_due {α : Type}
    (c : UPProtocol.Wires.Rpc.Client) (tie : ResponseTie)
    (d : Composition α) (pkt : UPProtocol.Wires.Rpc.Packet) (k : UPProtocol.Wires.Rpc.Clocks)
    (now : Nat) (avail : Bool) (token : UPProtocol.Wires.Rpc.Claim c)
    (hWall : k.wall = some now) (hDue : c.deadline < now) :
    let resp := receiveReplyArbitrated c tie d pkt k avail
    resp.gates = [] ∧ resp.charge = none ∧ resp.tieDebit = some .late ∧
    resp.update.call.openCall = false ∧ resp.update.call.last = c.last ∧
    resp.update.timeout = some (UPProtocol.Wires.Rpc.timeoutName c) := by
  have due : callDue c k.wall = true := by simp [callDue, hWall, token.pending, hDue]
  have h := receive_reply_arbitrated_due_expires_first c tie d pkt k avail due
  exact ⟨h.2.1, h.2.2.1, h.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

/-- An aged response (or any frame-only time refusal) on the arbitrated path is
refused under its own name and leaves the call pending for a later reply. -/
theorem receive_reply_arbitrated_aged_pending {α : Type}
    (c : UPProtocol.Wires.Rpc.Client) (tie : ResponseTie)
    (d : Composition α) (pkt : UPProtocol.Wires.Rpc.Packet) (k : UPProtocol.Wires.Rpc.Clocks)
    (now : Nat) (avail : Bool) (token : UPProtocol.Wires.Rpc.Claim c)
    (hCorr : decideTenure c tie = .ok token)
    (hMem : member c.plan pkt.sender = true)
    (hAged : profileTime c.deadline k = .responseAged)
    (hWall : k.wall = some now) (hTimely : now ≤ c.deadline) :
    let resp := receiveReplyArbitrated c tie d pkt k avail
    resp.update.call.openCall = true ∧ resp.update.call.last = some .responseAge ∧
      resp.update.timeout = none := by
  have timely : callDue c (some now) = false := by simp [callDue, Nat.not_lt.mpr hTimely]
  simp [receiveReplyArbitrated, hCorr, UPProtocol.Wires.Rpc.screen, hMem, hAged, hWall, timely,
    UPProtocol.Wires.Rpc.Verdict.failure, arbitrateStep, UPProtocol.Wires.Rpc.step,
    UPProtocol.Wires.Rpc.refuse, UPProtocol.Wires.Rpc.claimed, token.pending, hTimely]

/-- A failed call-clock read ends the call but posts no frame debit, for a member and a
nonmember alike: the frame is only the execution debit `late`. -/
theorem receive_reply_arbitrated_clock_no_charge {α : Type}
    (c : UPProtocol.Wires.Rpc.Client) (tie : ResponseTie)
    (d : Composition α) (pkt : UPProtocol.Wires.Rpc.Packet) (k : UPProtocol.Wires.Rpc.Clocks)
    (avail : Bool) (token : UPProtocol.Wires.Rpc.Claim c) (hWall : k.wall = none) :
    let resp := receiveReplyArbitrated c tie d pkt k avail
    resp.charge = none ∧ resp.update.call.openCall = false ∧ resp.tieDebit = some .late ∧
    resp.update.call.last = c.last := by
  have due : callDue c k.wall = true := by simp [callDue, hWall, token.pending]
  have h := receive_reply_arbitrated_due_expires_first c tie d pkt k avail due
  exact ⟨h.2.2.1, h.2.2.2.2.1, h.1, h.2.2.2.2.2.1⟩

/-- Within `checkEcho`, Stage 4a failures (`misaddressed`, `stale`, `wrongCall`) strictly precede
Stage 4b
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

/-- At the checked boundary, the first named diagnostic wins, even if every later
test would also fail. The outer setup, metadata and physical size checks have passed. -/
theorem first_reply_refusal {α : Type} (c : UPProtocol.Wires.Rpc.Client) (d : Composition α)
    (p : UPProtocol.Wires.Rpc.Packet) (avail : Bool) (n : Numbers)
    (hs : setup d = true) (hk : d.kind = .response)
    (hb : bindSource c.plan p.sender = .bound n) (fits : p.bytes.length ≤ d.outerCeiling)
    (why : UPProtocol.Wires.Rpc.Failure)
    (first : (if !integrity .response p.bytes (p.bytes.drop 48)
        (field p.bytes 29 1 == 0 || (details d (field p.bytes 29 1)).isSome ||
          (p.bytes.drop 48).isEmpty) then some (.wire .corrupt)
      else if field p.bytes 0 4 ∉ n.declared then some (.wire .undeclaredID)
      else if field p.bytes 0 4 ≠ n.expected then some (.wire .identityMismatch)
      else if field p.bytes 24 4 ≠ c.clientID then some .misaddressed
      else if (stamp p.bytes).incarnation ≠ c.sent.incarnation then some .stale
      else if (stamp p.bytes).counter ≠ c.sent.counter then some .wrongCall
      else if (field p.bytes 30 2 : Int) ≠ p.outer then some .outerStatus
      else none : Option UPProtocol.Wires.Rpc.Failure) = some why) :
    checkReply c d p avail = .error why := by
  split at first
  · rename_i bad; cases first
    exact integrity_precedes c d p avail hs hk (member_of_bound hb) fits (by simpa using bad)
  rename_i good
  simp only [Bool.not_eq_true', Bool.not_eq_false] at good
  split at first
  · rename_i hu; cases first
    exact identity_precedes_echo c d p avail n _ hs hk hb fits good (by simp [classifyID, hu])
  rename_i hd
  split at first
  · rename_i hi; cases first
    exact identity_precedes_echo c d p avail n _ hs hk hb fits good (by simp [classifyID, hd, hi])
  rename_i same
  exact echo_precedes_grammar c d p avail n _ hs hk hb fits good
    (by simp [classifyID, hd, same]) first

/-- A failed tie on a call that is not due yields exactly one disposition. There is no frame
debit or call update. -/
theorem serialized_failed_tie {α : Type} (c : UPProtocol.Wires.Rpc.Client) (tie : ResponseTie)
    (d : Composition α) (pkt : UPProtocol.Wires.Rpc.Packet) (k : UPProtocol.Wires.Rpc.Clocks)
    (avail : Bool) (why : TieRefusal) (timely : callDue c k.wall = false)
    (bad : decideTenure c tie = .error why) :
    let r := receiveReplyArbitrated c tie d pkt k avail
    r.tieDebit = some why ∧ r.charge = none ∧ r.gates = [] ∧ r.result = none ∧
      r.update = {call := c} := by
  simp [receiveReplyArbitrated, timely, bad]

/-- Incomplete evidence cannot invoke the wire while the call itself remains timely. -/
theorem serialized_age_required {α : Type} (c : UPProtocol.Wires.Rpc.Client) (tie : ResponseTie)
    (d : Composition α) (pkt : UPProtocol.Wires.Rpc.Packet) (k : UPProtocol.Wires.Rpc.Clocks)
    (avail : Bool) (token : UPProtocol.Wires.Rpc.Claim c) (ok : decideTenure c tie = .ok token)
    (timely : callDue c k.wall = false)
    (memberOK : member c.plan pkt.sender = true) (missing : k.ageDecided = false) :
    (receiveReplyArbitrated c tie d pkt k avail).gates = [.membership, .time] := by
  have h : profileTime c.deadline k ≠ .onTime := by simp [profile_time_checked, missing]
  simp [receiveReplyArbitrated, timely, ok, UPProtocol.Wires.Rpc.screen, memberOK, h,
    UPProtocol.Wires.Rpc.Screen.trace]

/-- Every updated saturating per-sender counter of a profile slot under `rustCeiling` is bounded
numerically by `2^32 - 1`. -/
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
incarnation without narrowing or saturation. -/
theorem rust_join_preserves_full_stamp (x : Slot) (s : Stamp) (j : Result)
    (hJoin : j.event = .join) :
    (account x s j).figures.join = some s := by
  simp [account, observe, hJoin]

-- Vary CRC, numerical identity, all echoes and status on the same screened path.
private def svc : RawSource := ⟨"server.example",13107,3,2,257⟩
private def meth : RouteKey := ⟨.response,257,none,.explicitNone⟩
private def call : UPProtocol.Wires.Rpc.Client :=
  { tenure := ⟨257,7,1⟩, clientID := 42, deadline := 100, sent := ⟨4,10⟩
    plan := ⟨meth,[⟨"sender",svc,meth,.unconfigured⟩],.unconfigured⟩ }
private def goodReply : Reply := ⟨0xd3bf92a1,call.clientID,call.sent,0,.ok,0⟩
private def packet (r : Reply) (outer : Int32) : UPProtocol.Wires.Rpc.Packet :=
  let body := XCDR2.frame [5,0,0,0,1,0,0,0]
  let front := (replyHeader r (48 + body.length)).toOption.getD []
  ⟨front ++ writeBE 8 (crc (front ++ body)).toNat ++ body, svc, some outer, 0xf007, true⟩
private def wrong := {goodReply with client := 0, sent := ⟨0,0⟩}
private def undeclared := packet {wrong with server := 0} 17

/-! ## The checked bounded receive -/

/-- The checked bounded receive keeps the receipt of `receiveValueBounded` (one replay update,
the same table history) and agrees with it on every frame within the inner input bound. -/
theorem receiveValueBoundedChecked_receipt {α : Type} (d : Composition α) (t : RustTable)
    (a : Arrival) (outer : Nat) (present available : Bool) :
    (receiveValueBoundedChecked d t a outer present available).receipt =
      (receiveValueBounded d t a outer present available).receipt := by
  simp only [receiveValueBoundedChecked, receiveValueBounded, receiveValueChecked_spec]
  split
  · split <;> rfl
  · rfl

/-- Within the inner input bound the checked bounded receive is `receiveValueBounded` itself. -/
theorem receiveValueBoundedChecked_within {α : Type} (d : Composition α) (t : RustTable)
    (a : Arrival) (outer : Nat) (present available : Bool)
    (hb : a.payload.length ≤ d.branchMax d.inner.effectiveMaxInput) :
    receiveValueBoundedChecked d t a outer present available =
      receiveValueBounded d t a outer present available := by
  simp only [receiveValueBoundedChecked, receiveValueBounded]
  exact receiveValueChecked_within d t.table _ outer present available hb

/-- The returned replay state of the checked bounded receive is a legal table history. -/
theorem receiveValueBoundedChecked_history {α : Type} (d : Composition α) (t : RustTable)
    (a : Arrival) (outer : Nat) (present available : Bool) :
    TableHistory (receiveValueBoundedChecked d t a outer present available).receipt.table := by
  rw [receiveValueBoundedChecked_receipt]
  exact serialized_history d t a outer present available

/-- A committed, refusal-free bounded frame beyond the inner input bound is refused as
`.invalidInput` with one element debit, and the result is that of every decoder: no decoder,
relabeled or permissive, is consulted. -/
theorem receiveValueBoundedChecked_over_inner_bound {α : Type} (d : Composition α)
    (t : RustTable) (a : Arrival) (outer : Nat) (present available : Bool) (j : Replay.Result)
    (hc : (receiveValue d t.table
      { a with formatOK := a.formatOK && decide (a.payload.length ≤ d.outerCeiling) }
      outer present available).receipt.stage = .committed j)
    (hr : j.refusal = none) (hb : a.payload.length > d.branchMax d.inner.effectiveMaxInput)
    (dec : Bytes → Except UPProtocol.Wires.Rpc.Failure α) :
    let v := receiveValueBoundedChecked d t a outer present available
    v.readback = some (.error .invalidInput) ∧
      v.charge = some (UPProtocol.Wires.Rpc.debit t.table.plan.key .invalidInput) ∧
      v = receiveValueCheckedWith dec d t.table
        { a with formatOK := a.formatOK && decide (a.payload.length ≤ d.outerCeiling) }
        outer present := by
  obtain ⟨_, hrb, hch⟩ := receiveValueChecked_over d t.table _ outer present available j hc hr hb
  exact ⟨hrb, hch, receiveValueChecked_over_decoder_free dec d t.table _ outer present
    available j hc hr hb⟩

/-! ## The claim-threaded arbitrated reply -/

/-- The claim-threaded arbitrated reply is observationally `receiveReplyArbitrated`: the tie
publishes the reservation, the frame is judged under the held claim, and the due-first commit on
the claimed state yields the same update, result, charge, gates and tie debit. -/
theorem receiveReplyArbitratedClaimed_eq {α : Type} (c : UPProtocol.Wires.Rpc.Client)
    (tie : ResponseTie) (d : Composition α) (pkt : UPProtocol.Wires.Rpc.Packet)
    (k : UPProtocol.Wires.Rpc.Clocks) (available : Bool) :
    receiveReplyArbitratedClaimed c tie d pkt k available =
      receiveReplyArbitrated c tie d pkt k available := by
  unfold receiveReplyArbitratedClaimed receiveReplyArbitrated
  split
  · rfl
  · cases decideTenure c tie with
    | error why => rfl
    | ok token =>
      simp only [UPProtocol.Wires.Rpc.commitHeldDueFirst_refines]
      rfl

/-- The claim-threaded arbitrated reply releases the claim on every tied arrival. -/
theorem receiveReplyArbitratedClaimed_releases {α : Type} (c : UPProtocol.Wires.Rpc.Client)
    (tie : ResponseTie) (d : Composition α) (pkt : UPProtocol.Wires.Rpc.Packet)
    (k : UPProtocol.Wires.Rpc.Clocks) (available : Bool)
    (token : UPProtocol.Wires.Rpc.Claim c) (tied : decideTenure c tie = .ok token)
    (notDue : callDue c k.wall = false) :
    (receiveReplyArbitratedClaimed c tie d pkt k available).update.call.claimed = false := by
  have nd : ((UPProtocol.Wires.Rpc.claimed token).openCall &&
      k.wall.all (fun t => (UPProtocol.Wires.Rpc.claimed token).deadline < t)) = false :=
    notDue
  simp only [receiveReplyArbitratedClaimed, notDue, Bool.false_eq_true, ↓reduceIte, tied,
    UPProtocol.Wires.Rpc.commitHeldDueFirst, nd]
  exact UPProtocol.Wires.Rpc.commitHeld_arrival_releases _ _ _

/-- The claim-threaded arbitrated reply keeps the held refusal order: a due call is the one
execution debit `.late`; an undeclared sender of a tied, timely frame is `.membership`. -/
theorem receiveReplyArbitratedClaimed_refusals {α : Type} (c : UPProtocol.Wires.Rpc.Client)
    (tie : ResponseTie) (d : Composition α) (pkt : UPProtocol.Wires.Rpc.Packet)
    (k : UPProtocol.Wires.Rpc.Clocks) (available : Bool) :
    (callDue c k.wall = true →
      (receiveReplyArbitratedClaimed c tie d pkt k available).tieDebit = some .late) ∧
    (∀ token, callDue c k.wall = false → decideTenure c tie = .ok token →
      member c.plan pkt.sender = false →
      (receiveReplyArbitratedClaimed c tie d pkt k available).result =
        some (.error .membership)) ∧
    (∀ token, callDue c k.wall = false → decideTenure c tie = .ok token →
      member c.plan pkt.sender = true → profileTime c.deadline k = .onTime →
      (pkt.present && pkt.encoding == d.outer) = false →
      (receiveReplyArbitratedClaimed c tie d pkt k available).result =
        some (.error .unprotected)) := by
  refine ⟨fun due => by simp [receiveReplyArbitratedClaimed, due], ?_, ?_⟩
  · intro token nd ok nm
    simp [receiveReplyArbitratedClaimed, nd, ok, UPProtocol.Wires.Rpc.screen,
      UPProtocol.Wires.Rpc.claimed, nm]
  · intro token nd ok m ot np
    simp [receiveReplyArbitratedClaimed, nd, ok, UPProtocol.Wires.Rpc.screen,
      UPProtocol.Wires.Rpc.claimed, m, ot, np]

end UPProtocol.Profile.Wires.Serialized
