import UPProtocol.Spec.Wires.Serialized
import UPProtocol.Thm.Wires.Identity
import UPProtocol.Thm.Wires.Rpc
import UPProtocol.Thm.Wires.Slots
import UPProtocol.Thm.Wires.Xcdr

/-!
# Checked formats, storage and protected delivery

## Main definitions
send and read use fixed formats. receiveValue commits replay before inner decode.

## Main theorems
read_counted and committed_on_failure separate complete input from storage and replay.

## up-spec References
* up-l1/wires/serialized/format-and-encoding.adoc (req~wire-serialized-one-format~1,
  req~wire-serialized-largest-encoding-stated~1): `counted_maximum_attained`
* up-l1/wires/serialized/decoding-refusals-and-examples.adoc
  (req~wire-serialized-decode-input-only~1)
* up-l1/wires/e2e-profile-v1/common-header-and-crc.adoc
  (req~wire-e2e-common-corrupt-excluded-combinations~1): `forbidden_body_corrupt`
* up-l1/wires/e2e/frame-checks-and-refusals.adoc (req~wire-e2e-corrupt-first~1,
  req~wire-e2e-undeclared-before-mismatch~1): `integrity_precedes`, `ceiling_precedes_source`,
  `membership_precedes_wire`,
  `unbound_undeclared_precedes_mismatch`, `unbound_declared_mismatch`
* up-l1/wires/native/bounded-execution-and-deadlines.adoc
  (req~wire-native-clock-failure-fail-closed~1): `receive_reply_clock_failure_uncharged`
-/

namespace UPProtocol.Wires.Serialized

open E2E

open Replay

/-- Successful parsing of the counted contract accounts for every supplied octet. -/
theorem read_counted (bs v : Bytes) (ok : parse .counted bs = some v) :
    4 + v.length = bs.length ∧ readLE (bs.take 4) = v.length ∧ v = bs.drop 4 := by
  simp [parse] at ok
  obtain ⟨⟨_,_⟩,rfl⟩ := ok
  rw [List.length_drop]
  exact ⟨by omega, by omega, rfl⟩

/-- Cleanup restores storage and sends no prefix on every codec refusal. -/
theorem write_cleanup (f : Format) (g : Grant) (v : Bytes) (alloc : Bool) (r : Write)
    (out : send f g v alloc = some r) (bad : r.failure.isSome = true) :
    r.storage = g.storage ∧ r.sent = none ∧ r.held = false := by
  unfold send at out
  grind

/-- A published prefix is exactly the selected value's complete encoding, within both limits. -/
theorem sent_bytes (f : Format) (g : Grant) (v : Bytes) (alloc : Bool) (r : Write) (n : Nat)
    (out : send f g v alloc = some r) (done : r.sent = some n) :
    approved f = true ∧ n ≤ g.capacity ∧ n ≤ g.bound ∧
      render f.codec v = some (r.storage.take n) := by
  unfold send at out
  split at out
  · contradiction
  split at out
  · cases out; contradiction
  · rename_i bs rendered
    split at out
    · cases out; contradiction
    split at out
    · cases out; contradiction
    cases out
    cases done
    simp [rendered]
    grind

/-- With available resources all six-check inputs publish a value. -/
theorem allocation_available (e : XCDR2.Endpoint) (bs : Bytes)
    (ok : XCDR2.ready e = true) (w : XCDR2.Schema)
    (h : XCDR2.structural e bs = some w) (scan : XCDR2.scan 8 w (XCDR2.bodyBytes bs) = true) :
    ∃ v, readXcdr e bs true = .ok v := by
  obtain ⟨v,eq⟩ := Option.isSome_iff_exists.mp ((XCDR2.decode_iff e bs ok).mpr ⟨w,h,scan⟩)
  exact ⟨v, by rw [readXcdr, eq]; rfl⟩

variable {α : Type}

/-- Six valid byte checks permit only publication or declared resource exhaustion,
including through the protected XCDR2 adapter (req~wire-xcdr2-decode-complete~1). -/
theorem xcdr_publication (e : XCDR2.Endpoint) (bs : Bytes) (id : Nat)
    (writeAlloc readAlloc available : Bool) (ready : XCDR2.ready e = true)
    (w : XCDR2.Schema) (h : XCDR2.structural e bs = some w)
    (scan : XCDR2.scan 8 w (XCDR2.bodyBytes bs) = true) :
    ∃ v, XCDR2.decode e bs = some v ∧
      decodeBody (xcdrContract e id writeAlloc readAlloc) bs available =
        if readAlloc && !available then .error .allocationFailed else .ok v := by
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp ((XCDR2.decode_iff e bs ready).mpr ⟨w,h,scan⟩)
  exact ⟨v,hv,by simp [decodeBody,xcdrContract,hv]⟩

/-- A passing checked setup passes both the structural checks and the route's extent policy. -/
theorem setup_check_split (d : Composition α) (lim : Option Nat)
    (ok : (setupCheck d lim).isOk = true) :
    (structuralCheck d lim).isOk = true ∧ (policyCheck d.policy d).isOk = true := by
  unfold setupCheck at ok
  cases h1 : structuralCheck d lim <;> cases h2 : policyCheck d.policy d <;>
    simp_all [bind, Except.bind, Except.isOk, Except.toBool]

/-- A passing setup under a given policy passes that policy and the structural checks. -/
theorem setup_under_policy_split (pol : DeploymentPolicy) (d : Composition α)
    (lim : Option Nat) (ok : (setupUnderPolicy pol d lim).isOk = true) :
    (policyCheck pol d).isOk = true ∧ (structuralCheck d lim).isOk = true := by
  unfold setupUnderPolicy at ok
  cases h1 : policyCheck pol d <;> cases h2 : structuralCheck d lim <;>
    simp_all [bind, Except.bind, Except.isOk, Except.toBool]

/-- A passing policy check: the policy is valid, governs this deployment and registers exactly
`(outer, maxExtent)`. -/
theorem policy_facts (pol : DeploymentPolicy) (d : Composition α)
    (ok : (policyCheck pol d).isOk = true) :
    pol.valid = true ∧ d.deployment = pol.deployment ∧ (d.outer, d.maxExtent) ∈ pol.ceilings := by
  unfold policyCheck at ok
  split at ok
  · simp [Except.isOk, Except.toBool] at ok
  split at ok
  · simp [Except.isOk, Except.toBool] at ok
  rename_i h1 h2
  have hv : pol.valid = true ∧ d.deployment = pol.deployment := by
    revert h1; cases pol.valid <;> cases h : (d.deployment == pol.deployment) <;> simp_all
  exact ⟨hv.1, hv.2, by simpa [List.contains_eq_mem] using h2⟩

/-- Helper decomposing a passing `structuralCheck` into its constituent invariants. -/
theorem structural_facts (d : Composition α) (lim : Option Nat)
    (ok : (structuralCheck d lim).isOk = true) :
    d.inner.checked = true ∧
    d.deployment.valid = true ∧
    privateGrammarsConsistent d.deployment = true ∧
    d.deployment.assigns d.outer d.described = true ∧
    d.outer ≠ d.inner.encoding ∧
    d.maxExtent ≤ maxHeaderLength ∧
    (∀ m, d.inner.maximum = some m →
      headerSize d.kind + m ≤ maxHeaderLength ∧ headerSize d.kind + m ≤ d.maxExtent) ∧
    (∀ inMax, d.inner.maxInput = some inMax →
      headerSize d.kind + inMax ≤ maxHeaderLength ∧ headerSize d.kind + inMax ≤ d.maxExtent) ∧
    headerSize d.kind + d.inner.minimum ≤ d.maxExtent ∧
    headerSize d.kind + d.inner.minimum ≤ d.routeBound := by
  have hok : structuralCheck d lim = .ok () := by
    cases h : structuralCheck d lim with
    | error _ => simp [h, Except.isOk, Except.toBool] at ok
    | ok u => cases u; rfl
  unfold structuralCheck at hok
  by_cases h1 : (!d.inner.checked) = true
  · rw [ite_eq_left h1] at hok; contradiction
  rw [ite_eq_right h1] at hok
  by_cases h2 : (!d.deployment.valid) = true
  · rw [ite_eq_left h2] at hok; contradiction
  rw [ite_eq_right h2] at hok
  by_cases h3 : (!d.deployment.assigns d.outer d.described) = true
  · rw [ite_eq_left h3] at hok; contradiction
  rw [ite_eq_right h3] at hok
  by_cases h4 : d.outer = d.inner.encoding
  · rw [ite_eq_left h4] at hok; contradiction
  rw [ite_eq_right h4] at hok
  by_cases h5 : d.maxExtent > maxHeaderLength
  · rw [ite_eq_left h5] at hok; contradiction
  rw [ite_eq_right h5] at hok
  by_cases h6 :
      (d.inner.maximum.any (fun m => lim.any (fun l => decide (headerSize d.kind + m > l)))) = true
  · rw [ite_eq_left h6] at hok; contradiction
  rw [ite_eq_right h6] at hok
  by_cases h7 :
      (d.inner.maximum.any (fun m => decide (headerSize d.kind + m > maxHeaderLength))) = true
  · rw [ite_eq_left h7] at hok; contradiction
  rw [ite_eq_right h7] at hok
  by_cases h8 : (d.inner.maximum.any (fun m => decide (headerSize d.kind + m > d.maxExtent))) = true
  · rw [ite_eq_left h8] at hok; contradiction
  rw [ite_eq_right h8] at hok
  by_cases h9 :
      (d.inner.maxInput.any (fun inMax =>
        decide (headerSize d.kind + inMax > maxHeaderLength))) = true
  · rw [ite_eq_left h9] at hok; contradiction
  rw [ite_eq_right h9] at hok
  by_cases h10 :
      (d.inner.maxInput.any (fun inMax => decide (headerSize d.kind + inMax > d.maxExtent))) = true
  · rw [ite_eq_left h10] at hok; contradiction
  rw [ite_eq_right h10] at hok
  by_cases h11 : headerSize d.kind + d.inner.minimum > d.maxExtent ∨
      headerSize d.kind + d.inner.minimum > d.routeBound
  · rw [ite_eq_left h11] at hok; contradiction
  have hvalid : d.inner.checked = true := by revert h1; cases d.inner.checked <;> simp
  have hdep : d.deployment.valid = true ∧ privateGrammarsConsistent d.deployment = true := by
    have hv : d.deployment.valid = true := by revert h2; cases d.deployment.valid <;> simp
    exact ⟨hv, Rpc.deployment_valid_consistent _ hv⟩
  have hass : d.deployment.assigns d.outer d.described = true := by
    revert h3; cases d.deployment.assigns d.outer d.described <;> simp
  have hmax : ∀ m, d.inner.maximum = some m →
      headerSize d.kind + m ≤ maxHeaderLength ∧ headerSize d.kind + m ≤ d.maxExtent := by
    intro m hm
    rw [hm] at h7 h8
    simp only [Option.any_some, decide_eq_true_eq] at h7 h8
    omega
  have hin : ∀ inMax, d.inner.maxInput = some inMax →
      headerSize d.kind + inMax ≤ maxHeaderLength ∧ headerSize d.kind + inMax ≤ d.maxExtent := by
    intro inMax hi
    rw [hi] at h9 h10
    simp only [Option.any_some, decide_eq_true_eq] at h9 h10
    omega
  exact ⟨hvalid, hdep.1, hdep.2, hass, h4, by omega, hmax, hin, by omega, by omega⟩

/-- Helper decomposing a passing checked `setupCheck` into its structural invariants. -/
theorem setup_facts (d : Composition α) (lim : Option Nat) (ok : (setupCheck d lim).isOk = true) :
    d.inner.checked = true ∧
    d.deployment.valid = true ∧
    privateGrammarsConsistent d.deployment = true ∧
    d.deployment.assigns d.outer d.described = true ∧
    d.outer ≠ d.inner.encoding ∧
    d.maxExtent ≤ maxHeaderLength ∧
    (∀ m, d.inner.maximum = some m →
      headerSize d.kind + m ≤ maxHeaderLength ∧ headerSize d.kind + m ≤ d.maxExtent) ∧
    (∀ inMax, d.inner.maxInput = some inMax →
      headerSize d.kind + inMax ≤ maxHeaderLength ∧ headerSize d.kind + inMax ≤ d.maxExtent) ∧
    headerSize d.kind + d.inner.minimum ≤ d.maxExtent ∧
    headerSize d.kind + d.inner.minimum ≤ d.routeBound :=
  structural_facts d lim (setup_check_split d lim ok).1

/-- Setup includes the whole header and the minimum success payload in both limits. -/
theorem usable (d : Composition α) (valid : setup d = true) :
    headerSize d.kind + d.inner.minimum ≤ d.maxExtent ∧ d.maxExtent < 2^32 ∧
    headerSize d.kind + d.inner.minimum ≤ d.routeBound ∧
    d.deployment.native ≠ some d.outer := by
  obtain ⟨_, hdep, _, hass, _, hlen, _, _, hmin1, hmin2⟩ := setup_facts d none valid
  simp only [Rpc.Deployment.valid, Bool.and_eq_true, decide_eq_true_eq] at hdep
  simp only [Rpc.Deployment.assigns, List.contains_eq_mem, decide_eq_true_eq] at hass
  have hmem : d.outer ∈ d.deployment.serialized.map (·.1) :=
    List.mem_map.mpr ⟨(d.outer, d.described), hass, rfl⟩
  have hne : d.deployment.native ≠ some d.outer := by
    intro heq
    rw [heq] at hdep
    simp only [Option.toList, List.cons_append, List.nil_append, List.nodup_cons] at hdep
    exact hdep.1.1.1.1 hmem
  exact ⟨hmin1, by unfold maxHeaderLength at hlen; omega, hmin2, hne⟩

/-- The protection wrapper consumes its reservation even if the declared allocation fails. -/
theorem protected_consumes (d : Composition α) (s t : Sender) (v : α) (available : Bool)
    (enabled : setup d = true) (route : d.kind ≠ .response) (lock : reserve s = .ok t) :
    let next := (sendProtected d s v available).1
    next.next = s.next + 1 ∧ next.busy = false := by
  have advanced := (reserve_once s t lock).2.1
  simp [sendProtected,enabled,route,lock]
  split
  · exact ⟨advanced,rfl⟩
  split <;> exact ⟨advanced,rfl⟩

/-- The response path uses the actual raw check, ahead of time, length and CRC. At a timely
reading the call stays pending with the refusal recorded. -/
theorem reply_stops (c : Rpc.Client) (tie : Rpc.Tenure) (d : Composition α)
    (p : Rpc.Packet) (now : Nat) (avail : Bool) (token : Rpc.Claim c)
    (tied : Rpc.correlate c tie = some token) (missing : member c.plan p.sender = false)
    (timely : now ≤ c.deadline) :
    let r := receiveReply c tie d p now avail
    r.gates = [.membership] ∧ r.charge = some (Rpc.debit c.plan.key .membership) ∧
      r.update.call = Rpc.refuse token .membership := by
  simp [receiveReply,receiveReplyClocked,tied,Rpc.screen,missing,Rpc.Screen.trace,Rpc.step,
    Rpc.Failure.chargesFrame,timely]

/-- The same membership refusal read after `D` keeps its gate and charge,
records the refusal and expires the call at that instant instead of leaving it open. -/
theorem reply_stops_late (c : Rpc.Client) (tie : Rpc.Tenure) (d : Composition α)
    (p : Rpc.Packet) (now : Nat) (avail : Bool) (token : Rpc.Claim c)
    (tied : Rpc.correlate c tie = some token) (missing : member c.plan p.sender = false)
    (late : c.deadline < now) :
    let r := receiveReply c tie d p now avail
    r.gates = [.membership] ∧ r.charge = some (Rpc.debit c.plan.key .membership) ∧
      r.update.call = {Rpc.refuse token .membership with openCall := false} ∧
      r.update.timeout = some (Rpc.timeoutName (Rpc.refuse token .membership)) := by
  simp [receiveReply,receiveReplyClocked,tied,Rpc.screen,missing,Rpc.Screen.trace,Rpc.step,
    Rpc.Failure.chargesFrame,Nat.not_le.mpr late]

/-- Missing raw membership precludes time, format, payload, slot and codec checks. -/
theorem ingress_stops (d : Composition α) (t : Table) (a : Arrival) (outer : Nat)
    (present available : Bool) (missing : member t.plan a.sender = false) :
    receiveValue d t a outer present available =
      ⟨⟨t,.membership⟩,none,some (Rpc.debit t.plan.key .membership),[.membership]⟩ := by
  simp [receiveValue,ingress,Rpc.screen,missing,receiptOf,stopped,Rpc.Screen.trace]

/-- Missing protection on an on-time frame leaves sender state unchanged.
For expired arrivals (`a.onTime = false`), see `expired_before_unprotected`. -/
theorem unprotected (d : Composition α) (t : Table) (a : Arrival) (outer : Nat)
    (present available : Bool) (known : member t.plan a.sender = true) (time : a.onTime = true)
    (bad : present = false ∨ outer ≠ d.outer) :
    receiveValue d t a outer present available =
      ⟨⟨t,.unprotected⟩,none,some (Rpc.debit t.plan.key .unprotected),
        [.membership,.time,.protection]⟩ := by
  rcases bad with h | h <;>
    simp [receiveValue,ingress,Rpc.screen,known,time,h,receiptOf,stopped,Rpc.Screen.trace]

/-- An expired arrival (`a.onTime = false`) stops at the time gate with `.ttl`
before protection or replay checks, leaving sender state unchanged. -/
theorem expired_before_unprotected (d : Composition α) (t : Table) (a : Arrival) (outer : Nat)
    (present available : Bool) (known : member t.plan a.sender = true) (late : a.onTime = false) :
    receiveValue d t a outer present available =
      ⟨⟨t,.ttl⟩,none,some (Rpc.debit t.plan.key .ttl),[.membership,.time]⟩ := by
  simp [receiveValue,ingress,Rpc.screen,known,late,receiptOf,stopped,Rpc.Screen.trace]

/-- Projection lemma: `receiveValue`'s receipt is definitionally the ingress
receipt, independent of `available` and inner decode outcome. For substantive replay-window
advancement on inner decode failure, see `committed_window`. -/
theorem committed_on_failure (d : Composition α) (t : Table) (a : Arrival) (outer : Nat)
    (present available : Bool) :
    (receiveValue d t a outer present available).receipt =
      receiptOf t (ingress d t a outer present) := rfl

/-- A failed correlation cannot change a new call's record or run membership. -/
theorem failed_tie (c : Rpc.Client) (t : Rpc.Tenure) (d : Composition α)
    (pkt : Rpc.Packet) (now : Nat) (avail : Bool) (bad : t ≠ c.tenure) :
    receiveReply c t d pkt now avail = ⟨{call := c},none,none,[]⟩ := by
  simp [receiveReply,receiveReplyClocked,Rpc.correlate,bad]

/-- Inner failure cannot undo a forward high-water advance or an accepted late mark. -/
theorem committed_window (d : Composition α) (t : Table) (a : Arrival) (available : Bool)
    (i : Nat) (r : Reference) (memberOK : member t.plan a.sender = true) (time : a.onTime = true)
    (valid : setup d = true) (kind : d.kind = incoming t.plan.key)
    (fits : a.payload.length ≤ d.outerCeiling) (pass : preflight t a = .ok i)
    (free : (t.cells i).held = none)
    (here : reference (t.cells i).state = some r)
    (same : (stamp a.payload).incarnation = r.incarnation)
    (legal : (judge (t.policy i).route r.window (stamp a.payload).counter).refusal = none) :
    let after := (receiveValue d t a d.outer true available).receipt.table
    ∃ next, reference (after.cells i).state = some next ∧
      next.window.high = max r.window.high (stamp a.payload).counter ∧
      Remembered next.window (stamp a.payload).counter := by
  have gate : ingress d t a d.outer true = .checked (receive t a) := by
    simp [ingress,Rpc.screen,memberOK,time,valid,kind,Nat.not_lt.mpr fits]
  dsimp only
  rw [committed_on_failure,gate,receiptOf]
  obtain ⟨state,_,_⟩ := current_commit _ _ _ _ pass free here same
  exact ⟨_,state,high_after _ _ _,delivery_marks _ _ _ legal⟩

/-- When `setup` succeeds for an XCDR2 composition, every admitted writer schema
(including longer evolved writers) fits inside `d.maxExtent` alongside the E2E header. -/
theorem xcdr_all_writers_fit (e : XCDR2.Endpoint) (id : Nat) (wa ra : Bool)
    (d : Composition XCDR2.Value)
    (hInner : d.inner = xcdrContract e id wa ra) (hSetup : setup d = true)
    (w : XCDR2.Schema) (hw : w ∈ XCDR2.writers e) :
    headerSize d.kind + XCDR2.extent w ≤ d.maxExtent := by
  obtain ⟨_, _, _, _, _, _, _, hInMax, _, _⟩ := setup_facts d none hSetup
  have hMaxLe : headerSize d.kind + XCDR2.maxInput e ≤ d.maxExtent := by
    have h := hInMax (XCDR2.maxInput e) (by simp [hInner, xcdrContract])
    exact h.2
  have hWriterLe : XCDR2.extent w ≤ XCDR2.maxInput e := by
    have hMem : XCDR2.extent w ∈ (XCDR2.writers e).map XCDR2.extent :=
      List.mem_map_of_mem hw
    have fold_ge : ∀ (xs : List Nat) (acc x : Nat), (x = acc ∨ x ∈ xs) → x ≤ xs.foldl max acc := by
      intro xs
      induction xs with
      | nil =>
        intro acc x hx
        rcases hx with rfl | hm
        · exact Nat.le_refl _
        · cases hm
      | cons a xs ih =>
        intro acc x hx
        simp only [List.foldl_cons]
        rcases hx with rfl | hm
        · exact Nat.le_trans (Nat.le_max_left _ _) (ih (max x a) (max x a) (.inl rfl))
        · rcases List.mem_cons.mp hm with rfl | htail
          · exact Nat.le_trans (Nat.le_max_right _ _) (ih (max acc x) (max acc x) (.inl rfl))
          · exact ih (max acc a) x (.inr htail)
    exact fold_ge ((XCDR2.writers e).map XCDR2.extent) 0 (XCDR2.extent w) (.inr hMem)
  omega

/-- A request frame longer than the composition ceiling stops at the encoding stage before the
replay commit; the table is unchanged and nothing is read back. -/
theorem oversize_not_committed (d : Composition α) (t : Table) (a : Arrival) (available : Bool)
    (memberOK : member t.plan a.sender = true) (time : a.onTime = true)
    (valid : setup d = true) (kind : d.kind = incoming t.plan.key)
    (big : d.maxExtent < a.payload.length) :
    let r := receiveValue d t a d.outer true available
    r.receipt = ⟨t,.encoding⟩ ∧ r.readback = none := by
  have hceil : d.outerCeiling < a.payload.length := by unfold Composition.outerCeiling; omega
  simp [receiveValue,ingress,Rpc.screen,memberOK,time,valid,kind,hceil,receiptOf]

/-- A request frame longer than the route payload bound `B` stops at the encoding stage before
replay commit even when within composition `P_max`. -/
theorem over_route_bound_not_committed (d : Composition α) (t : Table) (a : Arrival)
    (available : Bool) (memberOK : member t.plan a.sender = true) (time : a.onTime = true)
    (valid : setup d = true) (kind : d.kind = incoming t.plan.key)
    (big : d.routeBound < a.payload.length) :
    let r := receiveValue d t a d.outer true available
    r.receipt = ⟨t,.encoding⟩ ∧ r.readback = none := by
  have hceil : d.outerCeiling < a.payload.length := by unfold Composition.outerCeiling; omega
  simp [receiveValue,ingress,Rpc.screen,memberOK,time,valid,kind,hceil,receiptOf]

/-- Setup binds the outer identifier to this composition's exact description. -/
theorem setup_assigns (d : Composition α) (ok : setup d = true) :
    (d.outer, d.described) ∈ d.deployment.serialized := by
  have hass := (setup_facts d none ok).2.2.2.1
  simpa [Rpc.Deployment.assigns] using hass

private theorem unique_value {β : Type} (l : List (Nat × β)) (nd : (l.map (·.1)).Nodup)
    (k : Nat) (a b : β) (ha : (k, a) ∈ l) (hb : (k, b) ∈ l) : a = b := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at nd
    rcases List.mem_cons.mp ha with ea | ma <;> rcases List.mem_cons.mp hb with eb | mb
    · rw [← ea] at eb; exact (Prod.mk.inj eb).2.symm
    · exact absurd ⟨(k, b), mb, by rw [← ea]⟩ nd.1
    · exact absurd ⟨(k, a), ma, by rw [← eb]⟩ nd.1
    · exact ih nd.2 ma mb

/-- Injectivity across enabled compositions: two compositions that pass setup
in one deployment with the same identifier have the same whole on-wire format description:
inner grammar and version, and the presence and grammar of error and refusal detail.
For deployment-level physical `P_max` agreement, see `same_policy_same_ceiling`. -/
theorem same_id_same_format (d e : Composition α) (okd : setup d = true) (oke : setup e = true)
    (shared : d.deployment = e.deployment) (same : d.outer = e.outer) :
    d.described = e.described := by
  have vd : d.deployment.valid = true := (setup_facts d none okd).2.1
  simp only [Rpc.Deployment.valid, Bool.and_eq_true, decide_eq_true_eq] at vd
  have nd : (d.deployment.serialized.map (·.1)).Nodup := (List.nodup_append.mp vd.1.1.1).2.1
  have hd := setup_assigns d okd
  have he := setup_assigns e oke
  rw [← shared, ← same] at he
  exact unique_value _ nd _ _ _ hd he

/-- A detail format's wire identity fixes its codec. -/
theorem codec_of_grammarId (f g : Format) (h : f.grammarId = g.grammarId) : f.codec = g.codec := by
  simp only [Format.grammarId, Rpc.Grammar.mk.injEq] at h
  cases hf : f.codec <;> cases hg : g.codec <;> simp_all [Codec.grammar]

private theorem map_codec (x y : Option Format)
    (h : x.map Format.grammarId = y.map Format.grammarId) :
    x.map Format.codec = y.map Format.codec := by
  cases x <;> cases y <;> simp_all
  exact codec_of_grammarId _ _ h

/-- Under one identifier in one deployment, every response row has the same detail
presence and detail codec, so a valid advisory carrying `[1]` cannot be raw detail under one
enabled composition and an invalid counted body under another. -/
theorem same_id_same_details (d e : Composition α) (okd : setup d = true) (oke : setup e = true)
    (shared : d.deployment = e.deployment) (same : d.outer = e.outer) (row : Nat) :
    (details d row).map Format.codec = (details e row).map Format.codec := by
  have h := same_id_same_format d e okd oke shared same
  simp only [Composition.described, Rpc.Described.mk.injEq] at h
  unfold details
  split
  · exact map_codec _ _ h.2.2.2.1
  · exact map_codec _ _ h.2.2.2.2

/-- Counted strings have a finite grammar maximum; raw strings have none. -/
theorem counted_bounded (f : Format) (h : f.codec = .counted) :
    (bytesContract f).sizeClass = .bounded (4 + (2^32 - 1)) := by
  simp [bytesContract, Contract.sizeClass, h]

private theorem counted_length (n : Nat) (small : n < 2^32) :
    (render .counted (List.replicate n 0)).map List.length = some (4 + n) := by
  simp only [render, List.length_replicate, ite_eq_left small, Option.map_some, List.length_append,
    length_write_le]

/-- `req~wire-serialized-largest-encoding-stated~1`: the counted writer states the maximum it
attains. Every counted render is at most `4 + (2^32 - 1)` octets, a body of `2^32 - 1` octets
attains it, and that is the declared `maximum`; raw strings declare no maximum. -/
theorem counted_maximum_attained (f : Format) (h : f.codec = .counted) :
    (bytesContract f).maximum = some (4 + (2^32 - 1)) ∧
    (∀ v bs, render .counted v = some bs → bs.length ≤ 4 + (2^32 - 1)) ∧
    (render .counted (List.replicate (2^32 - 1) 0)).map List.length = some (4 + (2^32 - 1)) ∧
    (bytesContract {f with codec := .raw}).maximum = none := by
  refine ⟨by simp [bytesContract, h], fun v bs hr => ?_, ?_, by simp [bytesContract]⟩
  · simp only [render] at hr
    split at hr
    · cases hr
      simp only [List.length_append, length_write_le]
      omega
    · contradiction
  · exact counted_length _ (by decide)

/-- Every branch maximum lies within the outer ceiling. -/
theorem branch_max_le (d : Composition α) (n : Option Nat) : d.branchMax n ≤ d.outerCeiling := by
  cases n <;> simp [Composition.branchMax, Nat.min_le_left]

/-- Every detail input maximum lies within the outer ceiling. -/
theorem detail_input_le (d : Composition α) (f : Option Format) :
    d.detailInputMax f ≤ d.outerCeiling := by
  cases f <;> simp [Composition.detailInputMax, branch_max_le, Nat.min_le_left]

/-- Every detail output maximum lies within the outer ceiling. -/
theorem detail_output_le (d : Composition α) (f : Option Format) :
    d.detailOutputMax f ≤ d.outerCeiling := by
  cases f <;> simp [Composition.detailOutputMax, branch_max_le, Nat.min_le_left]

/-- The outer ceiling lies within `2^32 - 1`, `P_max` and `B`. -/
theorem outer_ceiling_bounds (d : Composition α) :
    d.outerCeiling ≤ maxHeaderLength ∧ d.outerCeiling ≤ d.maxExtent ∧
      d.outerCeiling ≤ d.routeBound := by
  unfold Composition.outerCeiling; omega

/-- The writer output reservation lies within the outer ceiling and covers every branch the route
can send: the success branch and, on a response route, both detail branches. It is an upper
bound, not a witnessed send size. -/
theorem attainable_output_bounds (d : Composition α) :
    d.attainableOutputMax ≤ d.outerCeiling ∧ d.branchMax d.inner.bound ≤ d.attainableOutputMax ∧
      (d.kind = .response → d.detailOutputMax d.errorDetail ≤ d.attainableOutputMax ∧
        d.detailOutputMax d.controlDetail ≤ d.attainableOutputMax) := by
  have h1 := branch_max_le d d.inner.bound
  have h2 := detail_output_le d d.errorDetail
  have h3 := detail_output_le d d.controlDetail
  unfold Composition.attainableOutputMax
  by_cases hk : d.kind = .response <;> simp [hk] <;> omega

/-- The reservation never exceeds the composition ceiling or the route bound; off a response
route it never exceeds the header plus any finite inner bound. -/
theorem reservation_bounds (d : Composition α) :
    reservation d ≤ d.maxExtent ∧ reservation d ≤ d.routeBound ∧
      (d.kind ≠ .response →
        d.inner.bound.all (fun n => reservation d ≤ headerSize d.kind + n)) := by
  have hc := outer_ceiling_bounds d
  have ha := (attainable_output_bounds d).1
  refine ⟨by unfold reservation; omega, by unfold reservation; omega, fun hk => ?_⟩
  unfold reservation Composition.attainableOutputMax Composition.branchMax
  cases d.inner.bound <;> simp [hk, Nat.min_le_right]

/-- Setup binds the checked codec to the exact inner descriptor used in the outer agreement. -/
theorem setup_binds_grammar (d : Composition α) (ok : setup d = true) :
    d.inner.valid = true ∧
    d.inner.binding = ⟨d.inner.encoding, d.inner.grammar, d.inner.version⟩ := by
  have h := (setup_facts d none ok).1
  simpa only [Contract.checked, Bool.and_eq_true, beq_iff_eq] using h

/-- A positive XCDR2 check requires an actual assignment in the supplied agreements. -/
theorem xcdr_identifier_agreed (dep : Rpc.Deployment) (extra : List Rpc.Grammar)
    (id version : Nat) (ok : xcdrIdentifierValid dep extra id version = true) :
    ⟨id, 3, version⟩ ∈ deploymentGrammars dep ++ extra ∧
      privateGrammarsConsistent dep extra = true := by
  simp only [xcdrIdentifierValid, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ⟨ok.1.2, ok.2⟩

/-- Private-identifier exclusivity against native protection: no enabled
serialized composition can reuse the deployment's native identifier for its inner or detail
grammar. -/
theorem private_grammar_ne_native (d : Composition α) (ok : setup d = true)
    (g : Rpc.Grammar) (hmem : g ∈ describedGrammars d.described) :
    d.deployment.native ≠ some g.encoding := by
  have hcons := (setup_facts d none ok).2.2.1
  have hass := setup_assigns d ok
  have hgs : g ∈ deploymentGrammars d.deployment ++ [] := by
    simp only [List.append_nil, deploymentGrammars, List.mem_flatMap]
    exact ⟨(d.outer, d.described), hass, hmem⟩
  unfold privateGrammarsConsistent at hcons
  have hg := List.all_eq_true.mp hcons g hgs
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hg
  exact hg.1.1.2

/-- Private-identifier exclusivity against outer serialized IDs: no enabled
serialized composition can share a private inner or detail identifier with any outer serialized
composition identifier in the same deployment. -/
theorem private_grammar_ne_outer (d : Composition α) (ok : setup d = true)
    (g : Rpc.Grammar) (hmem : g ∈ describedGrammars d.described)
    (outerId : Nat) (desc : Rpc.Described) (hout : (outerId, desc) ∈ d.deployment.serialized) :
    g.encoding ≠ outerId := by
  have hcons := (setup_facts d none ok).2.2.1
  have hass := setup_assigns d ok
  have hgs : g ∈ deploymentGrammars d.deployment ++ [] := by
    simp only [List.append_nil, deploymentGrammars, List.mem_flatMap]
    exact ⟨(d.outer, d.described), hass, hmem⟩
  unfold privateGrammarsConsistent at hcons
  have hg := List.all_eq_true.mp hcons g hgs
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
  intro heq
  apply hg.1.2
  rw [heq]
  exact List.mem_map.mpr ⟨(outerId, desc), hout, rfl⟩

/-- Private-identifier versioned exclusivity (`req~wire-xcdr2-identifier-not-other-format~2`):
within one deployment, any two enabled compositions referencing the same private inner or detail
identifier agree on both grammar identity and version. -/
theorem same_private_id_same_grammar (d e : Composition α) (okd : setup d = true)
    (oke : setup e = true) (shared : d.deployment = e.deployment)
    (g₁ g₂ : Rpc.Grammar) (hm₁ : g₁ ∈ describedGrammars d.described)
    (hm₂ : g₂ ∈ describedGrammars e.described) (heq : g₁.encoding = g₂.encoding) :
    g₁.grammar = g₂.grammar ∧ g₁.version = g₂.version := by
  have hcons := (setup_facts d none okd).2.2.1
  have hd := setup_assigns d okd
  have he := setup_assigns e oke
  rw [← shared] at he
  have hgs₁ : g₁ ∈ deploymentGrammars d.deployment ++ [] := by
    simp only [List.append_nil, deploymentGrammars, List.mem_flatMap]
    exact ⟨(d.outer, d.described), hd, hm₁⟩
  have hgs₂ : g₂ ∈ deploymentGrammars d.deployment := by
    simp only [deploymentGrammars, List.mem_flatMap]
    exact ⟨(e.outer, e.described), he, hm₂⟩
  unfold privateGrammarsConsistent at hcons
  have hg₁ := List.all_eq_true.mp hcons g₁ hgs₁
  simp only [Bool.and_eq_true] at hg₁
  have h' := List.all_eq_true.mp hg₁.2 g₂ (by simp [hgs₂])
  simp only [decide_eq_true_eq] at h'
  have := h' heq.symm
  exact ⟨this.1.symm, this.2.symm⟩

/-- `operational_ceiling_unique`: two operationally enabled
routes checked against one deployment policy with one outer identifier use one `P_max`, while
their local route bounds `B` may differ. -/
theorem operational_ceiling_unique (d e : Composition α) (okd : setup d = true)
    (oke : setup e = true) (pol : d.policy = e.policy) (same : d.outer = e.outer) :
    d.maxExtent = e.maxExtent := by
  obtain ⟨hv, _, hd⟩ := policy_facts _ d (setup_check_split d none okd).2
  obtain ⟨_, _, he⟩ := policy_facts _ e (setup_check_split e none oke).2
  rw [← pol, ← same] at he
  simp only [DeploymentPolicy.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
  exact unique_value d.policy.ceilings hv.1.2 d.outer d.maxExtent e.maxExtent hd he

/-- Counted strings expose their finite grammar bound to `effectiveMaxInput`; raw strings remain
unbounded. -/
theorem effective_max_input_bytes (f : Format) :
    (bytesContract f).effectiveMaxInput =
      if f.codec = .counted then some (4 + (2^32 - 1)) else none := by
  cases h : f.codec <;> simp [bytesContract, Contract.effectiveMaxInput, h]

/-- E2E declared maximum encoded length maps a finite inner largest encoding `M` to `M + H`
and an unbounded inner wire (`none`) to `none`. -/
theorem declared_max_length_formula (d : Composition α) :
    d.declaredMaxLength = d.inner.maximum.map (fun m => headerSize d.kind + m) := rfl

/-- The conservative admitted input bound never exceeds `2^32 - 1`, `P_max`, `routeBound` or the
outer ceiling. Branch coverage on a response route is `admitted_input_covers_branches`. -/
theorem admitted_input_bounds (d : Composition α) :
    d.admittedInputMax ≤ maxHeaderLength ∧
    d.admittedInputMax ≤ d.maxExtent ∧
    d.admittedInputMax ≤ d.routeBound ∧
    d.admittedInputMax ≤ d.outerCeiling := by
  have h1 := branch_max_le d d.inner.effectiveMaxInput
  have h2 := detail_input_le d d.errorDetail
  have h3 := detail_input_le d d.controlDetail
  have hc := outer_ceiling_bounds d
  have : d.admittedInputMax ≤ d.outerCeiling := by
    unfold Composition.admittedInputMax
    by_cases hk : d.kind = .response <;> simp [hk] <;> omega
  omega

/-- Off a response route only (`d.kind ≠ .response`) the admitted input bound never exceeds
`H + effectiveMaxInput`. Reply routes use `admitted_input_covers_branches` instead. -/
theorem admitted_input_success_only (d : Composition α) (hk : d.kind ≠ .response) :
    d.inner.effectiveMaxInput.all (fun n => d.admittedInputMax ≤ headerSize d.kind + n) := by
  unfold Composition.admittedInputMax Composition.branchMax
  cases d.inner.effectiveMaxInput <;> simp [hk, Nat.min_le_right]

/-- On a response route the admitted input bound covers every branch: success, ordinary error
detail and refusal detail (header only, bounded or unbounded). -/
theorem admitted_input_covers_branches (d : Composition α) (hk : d.kind = .response) :
    d.branchMax d.inner.effectiveMaxInput ≤ d.admittedInputMax ∧
      d.detailInputMax d.errorDetail ≤ d.admittedInputMax ∧
      d.detailInputMax d.controlDetail ≤ d.admittedInputMax := by
  unfold Composition.admittedInputMax
  simp [hk]
  omega

/-- An accepted reply passed setup on a response route and fits the bound of the branch its
row selects. -/
theorem check_reply_ok_bounded (c : Rpc.Client) (d : Composition α) (p : Rpc.Packet)
    (avail : Bool) (o : Rpc.Outcome α) (ok : checkReply c d p avail = .ok o) :
    setup d = true ∧ d.kind = .response ∧
      p.bytes.length ≤ d.rowInputMax (field p.bytes 29 1) := by
  simp only [checkReply, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
  split at ok
  · cases ok
  rename_i valid
  simp at valid
  refine ⟨valid.1, valid.2, ?_⟩
  split at ok
  · cases ok
  split at ok
  · cases ok
  split at ok
  · cases ok
  split at ok
  next =>
    split at ok
    · cases ok
    split at ok
    · cases ok
    split at ok
    · cases ok
    · exact Nat.le_of_not_lt (by assumption)
  next => cases ok

/-- An accepted reply never exceeds the
conservative admitted input bound over every response branch. The selected branch bound is
checked only after integrity, identity and echo, and `admitted_input_covers_branches` places
it below the admitted bound. -/
theorem reply_extent_fits_admitted (c : Rpc.Client) (d : Composition α) (p : Rpc.Packet)
    (avail : Bool) (o : Rpc.Outcome α) (ok : checkReply c d p avail = .ok o) :
    p.bytes.length ≤ d.admittedInputMax := by
  obtain ⟨_, hk, hlen⟩ := check_reply_ok_bounded c d p avail o ok
  have hcov := admitted_input_covers_branches d hk
  refine Nat.le_trans hlen ?_
  unfold Composition.rowInputMax details
  split
  · exact hcov.1
  · split
    · exact hcov.2.1
    · exact hcov.2.2

/-- `req~wire-e2e-common-corrupt-excluded-combinations~1`, `req~wire-e2e-corrupt-first~1`:
within the physical ceiling, a non-empty body on a row whose grammar is header only is corrupt
at every length and whatever data ID its declared sender names (bound or not), before source
binding, identity, echo, status or any grammar-derived size check. -/
theorem forbidden_body_corrupt (c : Rpc.Client) (d : Composition α) (p : Rpc.Packet)
    (avail : Bool) (hs : setup d = true) (hk : d.kind = .response)
    (known : member c.plan p.sender = true) (fits : p.bytes.length ≤ d.outerCeiling)
    (row : field p.bytes 29 1 ≠ 0) (none : details d (field p.bytes 29 1) = none)
    (body : p.bytes.drop 48 ≠ []) :
    checkReply c d p avail = .error (.wire .corrupt) := by
  have hc : ¬ d.outerCeiling < p.bytes.length := by omega
  simp [checkReply, hs, hk, known, hc, none, row, body, integrity, bind, Except.bind, throw,
    throwThe, MonadExceptOf.throw]

/-- Refusal precedence at the screened reply boundary: within the physical ceiling,
a failed integrity check from a declared sender is reported as corruption whether or not that
sender binds, whatever the identity, echo or status (`req~wire-e2e-corrupt-first~1`). -/
theorem integrity_precedes (c : Rpc.Client) (d : Composition α) (p : Rpc.Packet) (avail : Bool)
    (hs : setup d = true) (hk : d.kind = .response) (known : member c.plan p.sender = true)
    (fits : p.bytes.length ≤ d.outerCeiling)
    (bad : integrity .response p.bytes (p.bytes.drop 48)
      (field p.bytes 29 1 == 0 || (details d (field p.bytes 29 1)).isSome ||
        (p.bytes.drop 48).isEmpty) = false) :
    checkReply c d p avail = .error (.wire .corrupt) := by
  have hc : ¬ d.outerCeiling < p.bytes.length := by omega
  simp only [checkReply, hs, hk, known, hc, bad, bind, Except.bind, throw, throwThe,
    MonadExceptOf.throw]
  simp

/-- After integrity, a numerical identity fault precedes the echo, status and grammar checks. -/
theorem identity_precedes_echo (c : Rpc.Client) (d : Composition α) (p : Rpc.Packet)
    (avail : Bool) (n : Numbers) (why : Fault) (hs : setup d = true) (hk : d.kind = .response)
    (hb : bindSource c.plan p.sender = .bound n) (fits : p.bytes.length ≤ d.outerCeiling)
    (good : integrity .response p.bytes (p.bytes.drop 48)
      (field p.bytes 29 1 == 0 || (details d (field p.bytes 29 1)).isSome ||
        (p.bytes.drop 48).isEmpty) = true)
    (id : classifyID n (field p.bytes 0 4) = some why) :
    checkReply c d p avail = .error (.wire why) := by
  have hc : ¬ d.outerCeiling < p.bytes.length := by omega
  simp only [checkReply, hs, hk, member_of_bound hb, hb, hc, good, id, bind, Except.bind, throw,
    throwThe, MonadExceptOf.throw]
  simp

/-- After integrity and identity, the echo and status check precedes selected-grammar
validation, so an echo fault is never reported as malformed input. -/
theorem echo_precedes_grammar (c : Rpc.Client) (d : Composition α) (p : Rpc.Packet)
    (avail : Bool) (n : Numbers) (why : Rpc.Failure) (hs : setup d = true)
    (hk : d.kind = .response) (hb : bindSource c.plan p.sender = .bound n)
    (fits : p.bytes.length ≤ d.outerCeiling)
    (good : integrity .response p.bytes (p.bytes.drop 48)
      (field p.bytes 29 1 == 0 || (details d (field p.bytes 29 1)).isSome ||
        (p.bytes.drop 48).isEmpty) = true)
    (id : classifyID n (field p.bytes 0 4) = none)
    (echo : Rpc.checkEcho ⟨c.clientID,c.sent,p.outer⟩ p.bytes = some why) :
    checkReply c d p avail = .error why := by
  have hc : ¬ d.outerCeiling < p.bytes.length := by omega
  simp only [checkReply, hs, hk, member_of_bound hb, hb, hc, good, id, echo, bind, Except.bind,
    throw, throwThe, MonadExceptOf.throw]
  simp

/-! ### Corrupt first, undeclared before mismatch, whatever the sender -/

/-- The physical ceiling precedes source binding: on a response route a reply from a declared
sender longer than `outerCeiling` is `.encoding` whether or not that sender binds. -/
theorem ceiling_precedes_source (c : Rpc.Client) (d : Composition α) (p : Rpc.Packet)
    (avail : Bool) (hs : setup d = true) (hk : d.kind = .response)
    (known : member c.plan p.sender = true) (over : d.outerCeiling < p.bytes.length) :
    checkReply c d p avail = .error .encoding := by
  simp [checkReply, hs, hk, known, over, bind, Except.bind, throw, throwThe,
    MonadExceptOf.throw]

/-- Declared-sender membership comes first: a non-member is `.invalidMetadata` with no later
encoding, integrity or payload check, whatever the frame
(`req~wire-e2e-data-id-undeclared-source-no-later-encoding-check~1`). -/
theorem membership_precedes_wire (c : Rpc.Client) (d : Composition α) (p : Rpc.Packet)
    (avail : Bool) (hs : setup d = true) (hk : d.kind = .response)
    (missing : member c.plan p.sender = false) :
    checkReply c d p avail = .error .invalidMetadata := by
  simp [checkReply, hs, hk, missing, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- `req~wire-e2e-undeclared-before-mismatch~1`: an intact reply whose source binds no
numbers, naming a Data-ID outside every ID declared for the route's senders, is refused as an
undeclared data ID, never as an identity mismatch. -/
theorem unbound_undeclared_precedes_mismatch (c : Rpc.Client) (d : Composition α)
    (p : Rpc.Packet) (avail : Bool) (ids : List Nat) (hs : setup d = true)
    (hk : d.kind = .response) (known : member c.plan p.sender = true)
    (fits : p.bytes.length ≤ d.outerCeiling)
    (good : integrity .response p.bytes (p.bytes.drop 48)
      (field p.bytes 29 1 == 0 || (details d (field p.bytes 29 1)).isSome ||
        (p.bytes.drop 48).isEmpty) = true)
    (unbound : ∀ n, bindSource c.plan p.sender ≠ .bound n)
    (route : configureRoute c.plan = some ids) (outside : field p.bytes 0 4 ∉ ids) :
    checkReply c d p avail = .error (.wire .undeclaredID) := by
  have hc : ¬ d.outerCeiling < p.bytes.length := by omega
  have hf : unboundFault c.plan (field p.bytes 0 4) = some .undeclaredID := by
    simp [unboundFault, route, outside]
  simp only [checkReply, hs, hk, known, hc, good, bind, Except.bind, throw, throwThe,
    MonadExceptOf.throw]
  cases hb : bindSource c.plan p.sender
  case bound n => exact absurd hb (unbound n)
  all_goals simp [hf]

/-- Control: an intact reply whose unbindable source names a declared Data-ID (or whose plan
declares nothing) keeps the identity-mismatch refusal `.invalidMetadata`. -/
theorem unbound_declared_mismatch (c : Rpc.Client) (d : Composition α) (p : Rpc.Packet)
    (avail : Bool) (hs : setup d = true) (hk : d.kind = .response)
    (known : member c.plan p.sender = true) (fits : p.bytes.length ≤ d.outerCeiling)
    (good : integrity .response p.bytes (p.bytes.drop 48)
      (field p.bytes 29 1 == 0 || (details d (field p.bytes 29 1)).isSome ||
        (p.bytes.drop 48).isEmpty) = true)
    (unbound : ∀ n, bindSource c.plan p.sender ≠ .bound n)
    (inside : ∀ ids, configureRoute c.plan = some ids → field p.bytes 0 4 ∈ ids) :
    checkReply c d p avail = .error .invalidMetadata := by
  have hc : ¬ d.outerCeiling < p.bytes.length := by omega
  have hf : unboundFault c.plan (field p.bytes 0 4) = none := by
    cases hr : configureRoute c.plan with
    | none => simp [unboundFault, hr]
    | some ids => simp [unboundFault, hr, inside ids hr]
  simp only [checkReply, hs, hk, known, hc, good, bind, Except.bind, throw, throwThe,
    MonadExceptOf.throw]
  cases hb : bindSource c.plan p.sender
  case bound n => exact absurd hb (unbound n)
  all_goals simp [hf]

/-- `req~wire-native-clock-failure-fail-closed~1`: a tied, admitted reply that meets a failed
wall read ends the call with no frame debit, while a readable wall after `D` is the charged
`ttl` refusal. -/
theorem receive_reply_clock_failure_uncharged (c : Rpc.Client) (tie : Rpc.Tenure)
    (d : Composition α) (pkt : Rpc.Packet) (k : Rpc.Clocks) (avail : Bool) (token : Rpc.Claim c)
    (tied : Rpc.correlate c tie = some token) (known : member c.plan pkt.sender = true)
    (failed : k.wall = none) :
    let r := receiveReplyClocked c tie d pkt k avail
    r.charge = none ∧ r.result = some (.error .clockFailure) ∧ r.update.call.openCall = false ∧
      r.update.timeout = some (Rpc.timeoutName {c with claimed := false}) := by
  simp [receiveReplyClocked, tied, Rpc.screen, known, Rpc.timeVerdict, failed,
    Rpc.Verdict.failure, Rpc.Failure.chargesFrame, Rpc.step]

/-- The contrasting call-deadline refusal is charged once to the frame. -/
theorem receive_reply_ttl_charged (c : Rpc.Client) (tie : Rpc.Tenure) (d : Composition α)
    (pkt : Rpc.Packet) (now : Nat) (avail : Bool) (token : Rpc.Claim c)
    (tied : Rpc.correlate c tie = some token) (known : member c.plan pkt.sender = true)
    (late : isWithinDeadline now c.deadline = false) :
    (receiveReplyClocked c tie d pkt ⟨some now, none, none, true⟩ avail).charge =
      some (Rpc.debit c.plan.key .ttl) := by
  simp [receiveReplyClocked, tied, Rpc.screen, known, Rpc.timeVerdict, late,
    Rpc.Verdict.failure, Rpc.Failure.chargesFrame]

/-- An accepted reply never exceeds the combined outer ceiling (`min(2^32 - 1, P_max, B)`). -/
theorem reply_extent_fits_ceiling (c : Rpc.Client) (d : Composition α) (p : Rpc.Packet)
    (avail : Bool) (o : Rpc.Outcome α) (ok : checkReply c d p avail = .ok o) :
    p.bytes.length ≤ d.outerCeiling :=
  Nat.le_trans (reply_extent_fits_admitted c d p avail o ok) (admitted_input_bounds d).2.2.2

/-- An accepted reply never exceeds the composition's own ceiling. -/
theorem reply_extent_fits (c : Rpc.Client) (d : Composition α) (p : Rpc.Packet) (avail : Bool)
    (o : Rpc.Outcome α) (ok : checkReply c d p avail = .ok o) : p.bytes.length ≤ d.maxExtent := by
  have h := reply_extent_fits_ceiling c d p avail o ok
  unfold Composition.outerCeiling at h
  omega

/-- `emit_reply_fits_reservation` (`req~wire-e2e-header-format-method~1`,
`req~wire-e2e-common-length-value~1`): every successful response, success or detail, is the
48-byte method header (a checked 40-byte prefix and its eight CRC octets) followed by its body,
and `Length` carries the complete extent `48 + body`. That the extent fits `reservation d` is a
model bound on the conservative reservation, not a spec requirement. -/
theorem emit_reply_fits_reservation (d : Composition α) (r : Reply) (input : Body α)
    (avail : Bool) (bs : Bytes) (ok : emitReply d r input avail = .ok bs) :
    ∃ front body, replyHeader r (48 + body.length) = .ok front ∧
      bs = front ++ writeBE 8 (crc (front ++ body)).toNat ++ body ∧
      bs.length = 48 + body.length ∧ 48 + body.length ≤ reservation d := by
  unfold emitReply at ok
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals try simp at ok
  all_goals
    rename_i hlen _ front hfront
    subst ok
    have hl := reply_header_length r _ front hfront
    refine ⟨front, _, hfront, by simp, ?_, by omega⟩
    simp only [List.length_append, length_write_be, hl, List.length_nil] <;> omega

/-- Under one `DeploymentPolicy`, two enabled compositions sharing an outer identifier agree on
both their format description AND their physical composition ceiling `P_max`, while
local `routeBound` values may still differ. -/
theorem same_policy_same_ceiling (pol : DeploymentPolicy) (d e : Composition α)
    (lim₁ lim₂ : Option Nat)
    (okd : (setupUnderPolicy pol d lim₁).isOk = true)
    (oke : (setupUnderPolicy pol e lim₂).isOk = true)
    (same : d.outer = e.outer) :
    d.described = e.described ∧ d.maxExtent = e.maxExtent := by
  obtain ⟨pd, sd⟩ := setup_under_policy_split pol d lim₁ okd
  obtain ⟨pe, se⟩ := setup_under_policy_split pol e lim₂ oke
  obtain ⟨hvalid, hdd, hcd⟩ := policy_facts pol d pd
  obtain ⟨_, hpolE, hce⟩ := policy_facts pol e pe
  have hpol : pol.valid = true ∧ d.deployment = pol.deployment := ⟨hvalid, hdd⟩
  rw [← same] at hce
  have hv := hpol.1
  simp only [DeploymentPolicy.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
  have hceilEq : d.maxExtent = e.maxExtent :=
    unique_value pol.ceilings hv.1.2 d.outer d.maxExtent e.maxExtent hcd hce
  have hdep := hpol.1
  simp only [DeploymentPolicy.valid, Bool.and_eq_true, decide_eq_true_eq] at hdep
  have hdv := hdep.1.1.1
  simp only [Rpc.Deployment.valid, Bool.and_eq_true, decide_eq_true_eq] at hdv
  have nd : (pol.deployment.serialized.map (·.1)).Nodup := (List.nodup_append.mp hdv.1.1.1).2.1
  have hassD := (structural_facts d lim₁ sd).2.2.2.1
  have hassE := (structural_facts e lim₂ se).2.2.2.1
  rw [hpol.2] at hassD
  rw [hpolE, ← same] at hassE
  simp only [Rpc.Deployment.assigns, List.contains_eq_mem, decide_eq_true_eq] at hassD hassE
  exact ⟨unique_value _ nd _ _ _ hassD hassE, hceilEq⟩

-- Use the real derived server Data-ID and recompute the CRC after each edit.
private def server : RawSource := ⟨"server.example",13107,3,2,257⟩
private def method : RouteKey := ⟨.response,257,none,.explicitNone⟩
private def caller : Rpc.Client :=
  { tenure := ⟨257,7,1⟩, clientID := 0x7bf89893, deadline := 30
    sent := ⟨0x000102030405,0x0102030405060708090a⟩
    plan := ⟨method,[⟨"sender",server,method,.ofLocality method.locality⟩],
      .ofLocality method.locality⟩ }


/-! ## One input bound and one setup order -/

/-- On a route's own policy, `setupUnderPolicy` is `setupCheck`: both entry points name the same
refusal for every dual fault. -/
theorem setupUnderPolicy_own {α : Type} (d : Composition α) (lim : Option Nat) :
    setupUnderPolicy d.policy d lim = setupCheck d lim := rfl

/-- A bounded setup passes the held setup and keeps the whole ceiling `P_max` within the target's
extent arithmetic. -/
theorem setupCheckBounded_extent {α : Type} (d : Composition α) (lim : Nat)
    (ok : setupCheckBounded d (some lim) = .ok ()) :
    setupCheck d (some lim) = .ok () ∧ d.maxExtent ≤ lim := by
  unfold setupCheckBounded at ok
  cases h : setupCheck d (some lim) with
  | error e => simp [h, bind, Except.bind] at ok
  | ok u =>
    by_cases hm : d.maxExtent > lim
    · simp [h, hm, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
    · exact ⟨rfl, Nat.le_of_not_lt hm⟩

/-- A ceiling beyond the target's extent arithmetic is refused as
`.extentArithmeticOverflow`, even when the held setup passes. -/
theorem setupCheckBounded_over {α : Type} (d : Composition α) (lim : Nat)
    (ok : setupCheck d (some lim) = .ok ()) (over : d.maxExtent > lim) :
    setupCheckBounded d (some lim) = .error .extentArithmeticOverflow := by
  unfold setupCheckBounded
  simp [ok, over, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- The checked receive is `receiveValueCheckedWith` over the inner contract's `decodeBody`. -/
theorem receiveValueChecked_eq_with {α : Type} (d : Composition α) (t : Replay.Table)
    (a : Replay.Arrival) (outer : Nat) (present available : Bool) :
    receiveValueChecked d t a outer present available =
      receiveValueCheckedWith (fun bs => decodeBody d.inner bs available) d t a outer present :=
  rfl

/-- Whatever the decoder, the checked receipt is the ingress receipt of `receiveValue`. -/
theorem receiveValueCheckedWith_receipt {α : Type} (dec : Bytes → Except Rpc.Failure α)
    (d : Composition α) (t : Replay.Table) (a : Replay.Arrival) (outer : Nat) (present : Bool) :
    (receiveValueCheckedWith dec d t a outer present).receipt =
      receiptOf t (ingress d t a outer present) := rfl

/-- Whatever the decoder, the checked gates are the ingress trace of `receiveValue`. -/
theorem receiveValueCheckedWith_gates {α : Type} (dec : Bytes → Except Rpc.Failure α)
    (d : Composition α) (t : Replay.Table) (a : Replay.Arrival) (outer : Nat) (present : Bool) :
    (receiveValueCheckedWith dec d t a outer present).gates = (ingress d t a outer present).trace :=
  rfl

/-- A committed replay receipt implies the frame passed the composition ceiling at ingress. -/
theorem ingress_committed_le_ceiling {α : Type} (d : Composition α) (t : Replay.Table)
    (a : Replay.Arrival) (outer : Nat) (present : Bool) (j : Replay.Result)
    (hc : (receiptOf t (ingress d t a outer present)).stage = .committed j) :
    a.payload.length ≤ d.outerCeiling := by
  apply Nat.le_of_not_lt
  intro hover
  simp only [ingress, Rpc.screen] at hc
  repeat' (split at hc)
  all_goals simp only [receiptOf] at hc
  all_goals first | (simp at hc; done) | omega

/-- Over the inner input bound, the committed refusal-free branch never enters the decoder: the
result is the `.invalidInput` refusal with the ingress receipt and trace and one element debit,
a closed form in which the decoder does not occur. -/
theorem receiveValueCheckedWith_over {α : Type} (dec : Bytes → Except Rpc.Failure α)
    (d : Composition α) (t : Replay.Table) (a : Replay.Arrival) (outer : Nat) (present : Bool)
    (j : Replay.Result) (hc : (receiptOf t (ingress d t a outer present)).stage = .committed j)
    (hr : j.refusal = none) (hb : a.payload.length > d.branchMax d.inner.effectiveMaxInput) :
    receiveValueCheckedWith dec d t a outer present =
      ⟨receiptOf t (ingress d t a outer present), some (.error .invalidInput),
        some (Rpc.debit t.plan.key .invalidInput), (ingress d t a outer present).trace⟩ := by
  simp [receiveValueCheckedWith, hc, hr, hb]

/-- Over the inner input bound, any two decoders give the same checked result: the decode branch
is not entered. -/
theorem receiveValueCheckedWith_over_decoder_independent {α : Type}
    (dec₁ dec₂ : Bytes → Except Rpc.Failure α) (d : Composition α) (t : Replay.Table)
    (a : Replay.Arrival) (outer : Nat) (present : Bool) (j : Replay.Result)
    (hc : (receiptOf t (ingress d t a outer present)).stage = .committed j)
    (hr : j.refusal = none) (hb : a.payload.length > d.branchMax d.inner.effectiveMaxInput) :
    receiveValueCheckedWith dec₁ d t a outer present =
      receiveValueCheckedWith dec₂ d t a outer present := by
  rw [receiveValueCheckedWith_over dec₁ d t a outer present j hc hr hb,
    receiveValueCheckedWith_over dec₂ d t a outer present j hc hr hb]

/-- Within the inner input bound, the committed refusal-free branch hands the decoder exactly the
body after the header. -/
theorem receiveValueCheckedWith_within_decodes {α : Type} (dec : Bytes → Except Rpc.Failure α)
    (d : Composition α) (t : Replay.Table) (a : Replay.Arrival) (outer : Nat) (present : Bool)
    (j : Replay.Result) (hc : (receiptOf t (ingress d t a outer present)).stage = .committed j)
    (hr : j.refusal = none) (hb : a.payload.length ≤ d.branchMax d.inner.effectiveMaxInput) :
    (receiveValueCheckedWith dec d t a outer present).readback =
      some (dec (a.payload.drop (headerSize d.kind))) := by
  simp [receiveValueCheckedWith, hc, hr, Nat.not_lt.mpr hb]

/-- Without a committed refusal-free receipt there is no readback, for every decoder. -/
theorem receiveValueCheckedWith_uncommitted {α : Type} (dec : Bytes → Except Rpc.Failure α)
    (d : Composition α) (t : Replay.Table) (a : Replay.Arrival) (outer : Nat) (present : Bool)
    (h : ∀ j, (receiptOf t (ingress d t a outer present)).stage = .committed j →
      j.refusal.isSome = true) :
    (receiveValueCheckedWith dec d t a outer present).readback = none := by
  simp only [receiveValueCheckedWith]
  split
  · next j hj => simp [h j hj]
  · rfl

/-- A committed frame beyond the inner input bound is refused as `.invalidInput` and charged to
the element before any decode, with the receipt of `receiveValue`. -/
theorem receiveValueChecked_over {α : Type} (d : Composition α) (t : Replay.Table)
    (a : Replay.Arrival) (outer : Nat) (present available : Bool) (j : Replay.Result)
    (hc : (receiveValue d t a outer present available).receipt.stage = .committed j)
    (hr : j.refusal = none) (hb : a.payload.length > d.branchMax d.inner.effectiveMaxInput) :
    let v := receiveValueChecked d t a outer present available
    v.receipt = (receiveValue d t a outer present available).receipt ∧
      v.readback = some (.error .invalidInput) ∧
      v.charge = some (Rpc.debit t.plan.key .invalidInput) := by
  rw [committed_on_failure] at hc
  simp [receiveValueChecked, receiveValueCheckedWith_over _ d t a outer present j hc hr hb,
    committed_on_failure]

/-- Over the inner input bound the checked receive equals the decoder-parametric core at every
decoder `dec`, so `decodeBody` cannot affect the over-limit result. -/
theorem receiveValueChecked_over_decoder_free {α : Type} (dec : Bytes → Except Rpc.Failure α)
    (d : Composition α) (t : Replay.Table) (a : Replay.Arrival) (outer : Nat)
    (present available : Bool) (j : Replay.Result)
    (hc : (receiveValue d t a outer present available).receipt.stage = .committed j)
    (hr : j.refusal = none) (hb : a.payload.length > d.branchMax d.inner.effectiveMaxInput) :
    receiveValueChecked d t a outer present available =
      receiveValueCheckedWith dec d t a outer present := by
  rw [committed_on_failure] at hc
  exact receiveValueCheckedWith_over_decoder_independent _ dec d t a outer present j hc hr hb

/-- Stated on the header and the inner limit: a committed refusal-free frame longer than
`headerSize d.kind + lim` is refused as `.invalidInput` with one element debit, for every
decoder. -/
theorem receiveValueChecked_over_header {α : Type} (dec : Bytes → Except Rpc.Failure α)
    (d : Composition α) (t : Replay.Table) (a : Replay.Arrival) (outer : Nat)
    (present available : Bool) (j : Replay.Result) (lim : Nat)
    (hc : (receiveValue d t a outer present available).receipt.stage = .committed j)
    (hr : j.refusal = none) (hl : d.inner.effectiveMaxInput = some lim)
    (hb : a.payload.length > headerSize d.kind + lim) :
    receiveValueChecked d t a outer present available =
        receiveValueCheckedWith dec d t a outer present ∧
      (receiveValueChecked d t a outer present available).readback =
        some (.error .invalidInput) ∧
      (receiveValueChecked d t a outer present available).charge =
        some (Rpc.debit t.plan.key .invalidInput) := by
  have hb' : a.payload.length > d.branchMax d.inner.effectiveMaxInput := by
    rw [hl, Composition.branchMax]
    exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) hb
  obtain ⟨_, hrb, hch⟩ := receiveValueChecked_over d t a outer present available j hc hr hb'
  exact ⟨receiveValueChecked_over_decoder_free dec d t a outer present available j hc hr hb',
    hrb, hch⟩

/-- The pre-decode refactor is extensionally the earlier checked receive: `receiveValue`
everywhere except the committed refusal-free over-bound case, which overrides only the readback
and charge. -/
theorem receiveValueChecked_spec {α : Type} (d : Composition α) (t : Replay.Table)
    (a : Replay.Arrival) (outer : Nat) (present available : Bool) :
    receiveValueChecked d t a outer present available =
      match (receiveValue d t a outer present available).receipt.stage with
      | .committed j =>
        if j.refusal.isNone && decide (a.payload.length > d.branchMax d.inner.effectiveMaxInput)
        then { receiveValue d t a outer present available with
               readback := some (.error .invalidInput)
               charge := some (Rpc.debit t.plan.key .invalidInput) }
        else receiveValue d t a outer present available
      | _ => receiveValue d t a outer present available := by
  simp only [receiveValueChecked, receiveValueCheckedWith, receiveValue]
  cases hs : (receiptOf t (ingress d t a outer present)).stage with
  | committed j =>
    cases hr : j.refusal <;>
      by_cases hb : a.payload.length > d.branchMax d.inner.effectiveMaxInput <;> simp [hr, hb]
  | _ => rfl

/-- Within the inner input bound, the checked receive is `receiveValue` itself. -/
theorem receiveValueChecked_within {α : Type} (d : Composition α) (t : Replay.Table)
    (a : Replay.Arrival) (outer : Nat) (present available : Bool)
    (hb : a.payload.length ≤ d.branchMax d.inner.effectiveMaxInput) :
    receiveValueChecked d t a outer present available =
      receiveValue d t a outer present available := by
  rw [receiveValueChecked_spec]
  split <;> simp [Nat.not_lt.mpr hb]

namespace HammerFixA1

private def inner : Contract Bytes :=
  { valid := true, encoding := 0xF001, grammar := Codec.raw.grammar, version := 1, minimum := 0
    maximum := none, maxInput := some 4, grammarMax := none, allocateWrite := false
    allocateRead := false, encode := fun bs => some bs, decode := fun bs => some bs
    binding := ⟨0xF001, Codec.raw.grammar, 1⟩ }

end HammerFixA1

/-! ## The claim-threaded reply and the shared checked body -/

/-- The claim-threaded serialized reply is observationally `receiveReplyClocked`. -/
theorem receiveReplyClaimed_eq (c : Rpc.Client) (tie : Rpc.Tenure) (d : Composition α)
    (pkt : Rpc.Packet) (k : Rpc.Clocks) (available : Bool) :
    receiveReplyClaimed c tie d pkt k available = receiveReplyClocked c tie d pkt k available := by
  cases h : Rpc.correlate c tie with
  | none => simp [receiveReplyClaimed, receiveReplyClocked, Rpc.acquireClaim, h]
  | some token =>
    simp only [receiveReplyClaimed, receiveReplyClocked, Rpc.acquireClaim_eq h, h,
      Rpc.commitHeld_refines_step]
    rfl

/-- The claim-threaded serialized reply releases the claim on every tied arrival. -/
theorem receiveReplyClaimed_releases (c : Rpc.Client) (tie : Rpc.Tenure) (d : Composition α)
    (pkt : Rpc.Packet) (k : Rpc.Clocks) (available : Bool) (token : Rpc.Claim c)
    (tied : Rpc.correlate c tie = some token) :
    (receiveReplyClaimed c tie d pkt k available).update.call.claimed = false := by
  simp only [receiveReplyClaimed, Rpc.acquireClaim_eq tied]
  exact Rpc.commitHeld_arrival_releases _ _ _

/-- The shared checked body never enters the decoder beyond the inner input bound. -/
theorem decodeChecked_over (d : Composition α) (payload : Bytes) (available : Bool)
    (over : payload.length > d.branchMax d.inner.effectiveMaxInput) :
    decodeChecked d payload available = .error .invalidInput := by
  simp [decodeChecked, over]

/-- Within the bound the shared checked body is the inner decoder on the body. -/
theorem decodeChecked_within (d : Composition α) (payload : Bytes) (available : Bool)
    (within : ¬ payload.length > d.branchMax d.inner.effectiveMaxInput) :
    decodeChecked d payload available =
      decodeBody d.inner (payload.drop (headerSize d.kind)) available := by
  simp [decodeChecked, within]

/-- The checked receive decodes a committed, refusal-free arrival exactly through the shared
checked body, so a caller decoding an already judged receipt with `decodeChecked` reproduces
its readback without a second replay update or debit. -/
theorem receiveValueChecked_readback_decodeChecked (d : Composition α) (t : Replay.Table)
    (a : Replay.Arrival) (outer : Nat) (present available : Bool) (j : Replay.Result)
    (hc : (receiveValueChecked d t a outer present available).receipt.stage = .committed j)
    (hr : j.refusal = none) :
    (receiveValueChecked d t a outer present available).readback =
      some (decodeChecked d a.payload available) := by
  simp only [receiveValueChecked, receiveValueCheckedWith] at hc ⊢
  rw [hc]
  simp only [hr, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, decodeChecked]
  split <;> rfl

/-- On the claim-threaded serialized reply an undeclared sender is refused as `.membership` and
a missing or foreign outer encoding as `.unprotected`, both committed on the claimed state. -/
theorem receiveReplyClaimed_screen_refusals (c : Rpc.Client) (tie : Rpc.Tenure)
    (d : Composition α) (pkt : Rpc.Packet) (k : Rpc.Clocks) (available : Bool)
    (token : Rpc.Claim c) (tied : Rpc.correlate c tie = some token) :
    (member c.plan pkt.sender = false →
      (receiveReplyClaimed c tie d pkt k available).result = some (.error .membership)) ∧
    (member c.plan pkt.sender = true →
      Rpc.timeVerdict c.deadline k = .onTime →
      (pkt.present && pkt.encoding == d.outer) = false →
      (receiveReplyClaimed c tie d pkt k available).result = some (.error .unprotected)) := by
  constructor
  · intro nm
    simp [receiveReplyClaimed, Rpc.acquireClaim_eq tied, Rpc.screen, Rpc.claimed, nm]
  · intro m ot np
    simp [receiveReplyClaimed, Rpc.acquireClaim_eq tied, Rpc.screen, Rpc.claimed, m, ot, np]

end UPProtocol.Wires.Serialized
