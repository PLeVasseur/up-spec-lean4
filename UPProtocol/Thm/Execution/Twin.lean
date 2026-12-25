import UPProtocol.Spec.Execution.Twin

/-!
# uTwin cache and response guarantees

## Main theorems
 `latest_arrival` characterizes a finite arrival trace by reverse search.
`key_integrity` covers restores. `get_key` also covers arbitrary external maps.

## up-spec References
* up-l3/utwin/v2/README.adoc:146-157,224-226,256-280,331-359,387-398,452-506
  (`req~utwin-store-last-published-event~2`, `req~utwin-replacement-failure-invalidates-prior~1`,
  `dsn~utwin-getlastmessages-nonconcrete-topic-rejected~1`, `dsn~utwin-getlastmessages-notfound~2`)
* up-core-api/uprotocol/core/utwin/v2/utwin.proto:32-75
* up-core-api/uprotocol/v1/{uri,umessage,uattributes,uuid,ustatus}.proto
-/

namespace UPProtocol.Execution.Twin

/-- Cache keys agree with every stored source. -/
def consistent (c : Cache) : Prop := ∀ k p, c k = some p → p.topic = k

/-- Managed delivery preserves the key invariant. -/
theorem ingest_key (ms : List Uri) (c : Cache) (valid : consistent c) (p : Publication)
    (result : Storage) : consistent (ingest ms c p result) := by
  intro k x hx
  unfold ingest at hx
  split at hx
  · cases result <;> by_cases same : k = p.topic <;>
      simp [receive, same] at hx <;> first | exact valid k x hx | grind
  · exact valid k x hx

/-- A persistent image restored from empty is indexed by source. -/
theorem restore_key (ms : List Uri) (ps : List Publication) (c : Cache)
    (valid : consistent c) : consistent (ps.foldl (fun t p => ingest ms t p .stored) c) := by
  induction ps generalizing c with
  | nil => exact valid
  | cons p _ ih => exact ih _ (ingest_key ms c valid p .stored)

/-- All finite event histories, including restart and eviction, preserve source keys. -/
theorem key_integrity (ms : List Uri) (es : List Event) :
    consistent (es.foldl (step ms) empty) := by
  have start : consistent empty := by simp [consistent, empty]
  suffices ∀ xs : List Event, consistent (xs.reverse.foldl (step ms) empty) by
    simpa using this es.reverse
  intro xs
  induction xs with
  | nil => exact start
  | cons e es ih =>
    rw [List.reverse_cons]
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    cases e with
    | ingress p result => exact ingest_key ms _ ih p result
    | egress => exact ih
    | restart => exact start
    | restore ps => exact restore_key ms ps _ start
    | evict k =>
      intro u p h
      simp only [step] at h
      split at h <;> first | contradiction | exact ih _ _ h

/-- Last matching input wins over every earlier publication and the prior cache. -/
theorem latest_arrival (ps : List Publication) (c : Cache) (k : Uri) :
    ps.foldl receive c k = (last k ps <|> c k) := by
  suffices ∀ xs : List Publication, xs.reverse.foldl receive c k =
      (last k xs.reverse <|> c k) by simpa using this ps.reverse
  intro xs
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change (if k = p.topic then some p else ps.reverse.foldl receive c k) = _
    rw [ih]
    by_cases h : k = p.topic
    · simp [last, h]
    · simp [last, h]

/-- A failed managed write invalidates exactly its own key in the ingress step. -/
theorem failed_replacement (ms : List Uri) (c : Cache) (p : Publication)
    (valid : p.valid) (managed : p.topic ∈ ms) :
    let t := step ms c (.ingress p .failed)
    t p.topic = none ∧ ∀ k, k ≠ p.topic → t k = c k := by
  simp [step, ingest, valid, managed]
  grind

/-- A stale-serving policy cannot bring back the superseded value without a remote hit. -/
theorem failed_replacement_miss (ms : List Uri) (c : Cache) (p : Publication) (a : Access)
    (valid : p.valid) (managed : p.topic ∈ ms) (allowed : p.topic ∈ a.permitted)
    (miss : fallback a p.topic = none) :
    get a (step ms c (.ingress p .failed)) p.topic =
      ⟨p.topic, { code := .notFound }, none⟩ := by
  simp [get, allowed, choose, (failed_replacement ms c p valid managed).1, miss]

/-- A failed attempt outside the valid managed scope cannot evict any key. -/
theorem ignored_failure (ms : List Uri) (c : Cache) (p : Publication)
    (skip : p.valid = false ∨ p.topic ∉ ms) : step ms c (.ingress p .failed) = c := by
  rcases skip with h | h <;> simp [step, ingest, h]

/-- Successful managed ingress has the same arrival ordering as the reverse scan. -/
theorem stored_latest (ms : List Uri) (ps : List Publication) (c : Cache) (k : Uri)
    (ok : ∀ p ∈ ps, p.valid ∧ p.topic ∈ ms) :
    ps.foldl (fun t p => step ms t (.ingress p .stored)) c k = (last k ps <|> c k) := by
  rw [← latest_arrival]
  suffices ps.foldl (fun t p => step ms t (.ingress p .stored)) c = ps.foldl receive c by
    rw [this]
  induction ps generalizing c with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨valid, managed⟩ := ok p (by simp)
    simp only [List.foldl_cons, step, ingest, valid, List.contains_iff_mem.mpr managed,
      Bool.and_self, ↓reduceIte]
    exact ih _ (fun x hx => ok x (by simp [hx]))

/-- A floor on arrivals bounds the final timestamp relative only to that initial floor. -/
theorem initial_floor (n : Nat) (ps : List Publication) (c : Cache) (k : Uri)
    (old : ∀ p, c k = some p → n ≤ p.id.created)
    (bound : ∀ p ∈ ps, n ≤ p.id.created) :
    ∀ p, ps.foldl receive c k = some p → n ≤ p.id.created := by
  induction ps generalizing c with
  | nil => exact old
  | cons p ps ih =>
    apply ih
    · intro x hx
      unfold receive at hx
      split at hx
      · cases hx
        exact bound _ (by simp)
      · exact old _ hx
    · exact fun x hx => bound x (by simp [hx])

/-- Under pairwise nondecreasing timestamps every later same-topic write is nonregressing. -/
theorem ordered_pair (p q : Publication) (c : Cache) (same : p.topic = q.topic)
    (ordered : p.id.created ≤ q.id.created) :
    keepNewest (receive c p) q p.topic = some q ∧
    receive (receive c p) q p.topic = some q := by
  simp [keepNewest, receive, same, Nat.not_lt.mpr ordered]

/-- The optional consumer view refuses strictly older replacements. -/
theorem old_ignored (p q : Publication) (c : Cache) (same : p.topic = q.topic)
    (old : q.id.created < p.id.created) : keepNewest (receive c p) q = receive c p := by
  simp [keepNewest, receive, same, old]

private def event (t : Nat) : Publication :=
  { topic := ⟨"b", 4, 1, 1, 32768⟩,
    id := ⟨(t * 65536 + 28672).toUInt64, 9223372036854775808⟩ }

/-- An older event can arrive last, even when every arrival respects the initial lower bound. -/
theorem delayed_overwrites :
    let a := event 10
    let b := event 12
    let d := event 11
    [b, d].foldl receive empty a.topic = some d ∧
    [a, b, d].foldl receive empty a.topic = some d ∧
    a.id.created ≤ d.id.created ∧ d.id.created < b.id.created := by decide

/-- Two valid arrivals for one topic diverge only in the disposition of the second write. -/
theorem replacement_trace :
    let p := event 12
    let q := event 11
    let put := step [p.topic]
    let first := put empty (.ingress p .stored)
    let a : Access := ⟨"a", [p.topic], 0, true, none⟩
    first p.topic = some p ∧ put first (.ingress q .stored) p.topic = some q ∧
    get a (put first (.ingress q .failed)) p.topic =
      ⟨p.topic, { code := .notFound }, none⟩ := by decide

/-- The validated fallback checks the publication's full topic too. -/
theorem fallback_key (a : Access) (k : Uri) (p : Publication) (h : fallback a k = some p) :
    p.topic = k ∧ p.valid = true := by
  unfold fallback at h
  cases hp : a.peer <;> simp [hp, Option.bind_eq_some_iff, Option.filter_eq_some_iff] at h
  grind

/-- Authorization comes before selection, with no payload in the denial branch. -/
theorem denied (a : Access) (c : Cache) (k : Uri) (h : k ∉ a.permitted) :
    get a c k = ⟨k, { code := .permissionDenied }, none⟩ := by simp [get, h]

/-- Even externally supplied caches cannot return the wrong topic through get. -/
theorem get_key (a : Access) (c : Cache) (k : Uri) (p : Publication)
    (h : (get a c k).message = some p) : p.topic = k ∧ p.valid = true := by
  unfold get at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  rename_i value chosen
  simp only [choose] at chosen
  generalize hl : (c k).filter (fun m => m.topic == k && m.valid) = localValue at chosen
  have localKey (x : Publication) (hx : localValue = some x) : x.topic = k ∧ x.valid = true := by
    rw [hx] at hl
    simp [Option.filter_eq_some_iff] at hl
    exact hl.2
  have remoteKey := fallback_key a k p
  cases he : localValue <;> cases hf : fallback a k <;>
    simp [he, hf] at chosen <;> grind

/-- No choice of other attributes admits a mismatched encoding or body. -/
theorem presence (p : Publication) (e : UInt16) (bs : Bytes) :
    fromFields p none (some bs) = none ∧ fromFields p (some e) none = none ∧
    fromFields p (some e) (some bs) = some { p with data := some (e, bs) } := by
  exact ⟨rfl, rfl, rfl⟩

/-- Successful replies cannot be mistaken for remote errors with status OK. -/
theorem malformed_ok (r : Response) (ok : r.status.code = .ok)
    (bad : ∀ p, r.message = some p → p.topic ≠ r.topic ∨ p.valid = false) :
    consume r = .error .malformed := by
  unfold consume
  split <;> simp_all <;> grind

/-- Each occurrence selected by the server policy gets an independent lookup. -/
theorem batch_lift (dedup reject : Bool) (a : Access) (c : Cache) (ks : List Uri)
    (rs : List Response) (ok : batch dedup a c ks reject = .ok rs) :
    ks.all Uri.topic = true ∧ rs = (if dedup then ks.eraseDups else ks).map (get a c) := by
  unfold batch at ok
  split at ok <;> simp_all

/-- Any invalid key (method URI, wildcard, zero instance, etc.) in a batch rejects the
ENTIRE call with `InvalidArgument` before deduplication, permissions or lookups. -/
theorem batch_rejects_any_invalid (dedup reject : Bool) (a : Access) (c : Cache)
    (ks : List Uri) (k : Uri) (mem : k ∈ ks) (bad : k.topic = false) :
    batch dedup a c ks reject = .error .invalidArgument := by
  have hall : ks.all Uri.topic = false := by
    rw [List.all_eq_false]
    exact ⟨k, mem, by simp [bad]⟩
  simp [batch, hall]

/-- Independent empty and duplicate policies for concrete topic keys (`k.topic = true`). -/
theorem batch_choices (a : Access) (c : Cache) (k : Uri) (valid : k.topic = true) :
    batch true a c [] = .error .invalidArgument ∧ batch true a c [] false = .ok [] ∧
    batch true a c [k, k] = .ok [get a c k] ∧
    batch false a c [k, k] = .ok [get a c k, get a c k] := by
  simp [batch, valid, List.eraseDups, List.eraseDupsBy, List.eraseDupsBy.loop]

/--  (`badBatch`, `badKey`, `correctBatch`):
1. A batch mixing a permitted cached topic with a method URI returns whole-call `InvalidArgument`.
2. Wildcard (`major = 255`) and zero-instance (`instanceId = 0`) batches return `InvalidArgument`.
3. Positive control: concrete topics `[topic, topic2]` return `[.ok,.permissionDenied]`. -/
theorem batch_rejects_invalid_keys_whole_call :
    let topic : Uri := ⟨"b", 7, 1, 1, 32768⟩
    let meth : Uri := ⟨"b", 7, 1, 1, 1⟩
    let wild : Uri := { topic with major := 255 }
    let zeroInst : Uri := { topic with instanceId := 0 }
    let access : Access := ⟨"a", [topic], 0, false, none⟩
    let ev : Publication := ⟨topic, ⟨28672, 9223372036854775808⟩, .cs1, 0, some (7, [])⟩
    let isInv : Except UCode (List Response) → Bool := fun x =>
      match x with | .error .invalidArgument => true | _ => false
    isInv (batch true access (receive empty ev) [topic, meth]) = true ∧
    isInv (batch false access empty [wild]) = true ∧
    isInv (batch true access empty [zeroInst]) = true ∧
    (batch false access (receive empty ev) [topic, { topic with resource := 32769 }]).toOption.map
      (fun rs => rs.map (fun r => r.status.code)) = some [.ok, .permissionDenied] := by decide

/-- Round trip at the decoded field boundary, including status and message presence. -/
theorem field_round_trip (rs : List Response) : decode (encode rs) = some rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    unfold decode encode at *
    simp [List.mapM_cons, ih]

/-! ### `findResult` universal error-pinning and lookup theorems -/

/-- Looking up any topic in an empty response list yields `.error .malformed`. -/
theorem findResult_nil (k : Uri) : findResult k [] = .error .malformed := rfl

/-- When no response in `rs` matches topic `k`, `findResult` returns `.error .malformed`. -/
theorem findResult_missing (k : Uri) (rs : List Response) (hNone : ∀ r ∈ rs, r.topic ≠ k) :
    findResult k rs = .error .malformed := by
  have hFind : rs.find? (·.topic == k) = none := by
    rw [List.find?_eq_none]
    intro r hr
    simp [hNone r hr]
  simp [findResult, hFind]

/-- When the first matching response for `k` carries a valid matching publication with status
`.ok`, `findResult` returns `.ok p`. -/
theorem findResult_found_ok (k : Uri) (rs : List Response) (r : Response) (p : Publication)
    (hFind : rs.find? (·.topic == k) = some r) (hMsg : r.message = some p)
    (hCode : r.status.code = .ok) (hTop : p.topic = r.topic) (hVal : p.valid = true) :
    findResult k rs = .ok p := by
  simp [findResult, hFind, consume, hMsg, hCode, hTop, hVal]

/-- When the first matching response for `k` carries no message and a non-`.ok` status,
`findResult` preserves the exact remote status as `.error (.remote r.status)`. -/
theorem findResult_found_remote_error (k : Uri) (rs : List Response) (r : Response)
    (hFind : rs.find? (·.topic == k) = some r) (hMsg : r.message = none)
    (hCode : r.status.code ≠ .ok) :
    findResult k rs = .error (.remote r.status) := by
  simp [findResult, hFind, consume, hMsg, hCode]

/-- When the first matching response for `k` has status `.ok` but no message, `findResult`
returns `.error .malformed`. -/
theorem findResult_found_malformed_empty_ok (k : Uri) (rs : List Response) (r : Response)
    (hFind : rs.find? (·.topic == k) = some r) (hMsg : r.message = none)
    (hCode : r.status.code = .ok) :
    findResult k rs = .error .malformed := by
  simp [findResult, hFind, consume, hMsg, hCode]

/-- When the first matching response for `k` carries a message whose status is not `.ok`, whose
topic disagrees with `r.topic`, or which is invalid, `findResult` returns `.error .malformed`. -/
theorem findResult_found_malformed_bad_pub (k : Uri) (rs : List Response) (r : Response)
    (p : Publication) (hFind : rs.find? (·.topic == k) = some r) (hMsg : r.message = some p)
    (hBad : r.status.code ≠ .ok ∨ p.topic ≠ r.topic ∨ p.valid = false) :
    findResult k rs = .error .malformed := by
  rcases hBad with h | h | h <;> simp [findResult, hFind, consume, hMsg, h]

/-- Non-matching leading entries are skipped independently of response order. -/
theorem findResult_skips_nonmatching (k : Uri) (r : Response) (rs : List Response)
    (hNe : r.topic ≠ k) :
    findResult k (r :: rs) = findResult k rs := by
  have hBeq : (r.topic == k) = false := beq_eq_false_iff_ne.mpr hNe
  simp [findResult, List.find?, hBeq]

/-- A publication renders one header message (field 1), then one field-2 body when a payload is
present. -/
theorem publicationFields_tags (p : Publication) :
    (publicationFields p).map Basics.Field.tag = 1 :: p.data.toList.map (fun _ => 2) := by
  simp [publicationFields, Basics.Field.tag, Function.comp_def]

theorem stale_never_replaces (ms : List Uri) (c : Cache) (p old : Publication)
    (mode : Storage) (now : Nat) (found : c p.topic = some old)
    (newer : old.id.created > p.id.created) : ingestChecked ms c p mode now = c := by
  simp [ingestChecked, found, newer]

#guard let p := event 12
       let c := receive empty p
       let test := fun q => ingestChecked [p.topic] c q .failed 20 p.topic == some p
       test (event 11) && test { event 14 with ttl := 1 } &&
         test { event 15 with id := ⟨0,0⟩ } &&
         ingestChecked [p.topic] c { event 19 with ttl := 1 } .failed 20 p.topic == none

end UPProtocol.Execution.Twin
